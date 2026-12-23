import Canon.AlgebraicTopology.Spectrum.Symmetric.Skeleton

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open SSet.SymmetricSpectrum

universe u

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Skeleton

noncomputable section

/-- `S⁰` as the constant simplicial set on `Bool`. -/
def boolSSet : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)

/-- The constant vertex `b` of `S⁰`. -/
def boolPt (b : Bool) : 𝟙_ SSet.{u} ⟶ boolSSet.{u} where
  app _ := TypeCat.ofHom fun _ => ⟨b⟩

/-- `S⁰` as a pointed `Σ₀`-simplicial set, based at `false`. -/
def sphereZero : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin 0)))) :=
  Under.mk (Y := ⟨boolSSet.{u}, 1⟩) ⟨boolPt false, fun _ => by
    rw [Action.tensorUnit_ρ]; rfl⟩

instance (k : SimplexCategoryᵒᵖ) : Subsingleton ((𝟙_ SSet.{u}).obj k) := ⟨fun _ _ => rfl⟩

/-- The based map `S⁰ ∧ K₊ → Z` of `f : K → Z`, `(true, s) ↦ f s`, `(false, s) ↦ ∗`. -/
def ext0 {Z K : SSet.{u}} (b : 𝟙_ SSet.{u} ⟶ Z) (f : K ⟶ Z) : boolSSet.{u} ⊗ K ⟶ Z where
  app k := TypeCat.ofHom fun p =>
    if p.1.down then f.app k p.2 else b.app k ((toUnit K).app k p.2)
  naturality k k' θ := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨⟨v⟩, s⟩ => ?_
    cases v
    · change b.app k' ((toUnit K).app k' (K.map θ s)) = Z.map θ (b.app k ((toUnit K).app k s))
      rw [← NatTrans.naturality_apply b θ]
      exact congrArg _ (Subsingleton.elim _ _)
    · change f.app k' (K.map θ s) = Z.map θ (f.app k s)
      exact NatTrans.naturality_apply f θ s

/-- An equation of simplicial maps, read on a simplex. -/
theorem elem {W Z : SSet.{u}} {f g : W ⟶ Z} (h : f = g) (k : SimplexCategoryᵒᵖ) (x : W.obj k) :
    f.app k x = g.app k x := by
  rw [h]

/-- The inclusion `K → S⁰ × K`, `s ↦ (true, s)`. -/
def incl (K : SSet.{u}) : K ⟶ boolSSet.{u} ⊗ K := lift (toUnit K ≫ boolPt true) (𝟙 K)

theorem incl_ext0 {Z K : SSet.{u}} (b : 𝟙_ SSet.{u} ⟶ Z) (f : K ⟶ Z) :
    incl K ≫ ext0 b f = f :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

theorem incl_naturality {K K' Z : SSet.{u}} (g : K' ⟶ K) (h : boolSSet.{u} ⊗ K ⟶ Z) :
    incl K' ≫ (boolSSet.{u} ◁ g) ≫ h = g ≫ incl K ≫ h :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

theorem whiskerLeft_ext0 {Z K K' : SSet.{u}} (b : 𝟙_ SSet.{u} ⟶ Z) (g : K' ⟶ K) (f : K ⟶ Z) :
    (boolSSet.{u} ◁ g) ≫ ext0 b f = ext0 b (g ≫ f) := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨⟨v⟩, s⟩ => ?_)
  cases v
  · exact congrArg (fun y => b.app k y) (Subsingleton.elim _ _)
  · rfl

theorem ext0_comp {Z Z' K : SSet.{u}} (b : 𝟙_ SSet.{u} ⟶ Z) (f : K ⟶ Z) (g : Z ⟶ Z') :
    ext0 b f ≫ g = ext0 (b ≫ g) (f ≫ g) := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨⟨v⟩, s⟩ => ?_)
  cases v <;> rfl

theorem ext0_const {Z K : SSet.{u}} (b : 𝟙_ SSet.{u} ⟶ Z) (t : K ⟶ 𝟙_ SSet.{u}) :
    ext0 b (t ≫ b) = toUnit _ ≫ b := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨⟨v⟩, s⟩ => ?_)
  cases v <;> exact congrArg (fun y => b.app k y) (Subsingleton.elim _ _)

theorem ext0_lift {Z Z' K : SSet.{u}} (b : 𝟙_ SSet.{u} ⟶ Z) (b' : 𝟙_ SSet.{u} ⟶ Z')
    (σ : Z ⊗ Δ[1] ⟶ Z') (hσ : (b ▷ Δ[1]) ≫ σ = toUnit _ ≫ b') (f : K ⟶ Z) (t : K ⟶ Δ[1]) :
    ext0 b' (lift f t ≫ σ) = lift (ext0 b f) (snd _ _ ≫ t) ≫ σ := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨⟨v⟩, s⟩ => ?_)
  cases v
  · exact (congrArg (fun y => b'.app k y) (Subsingleton.elim _ _)).trans
      (elem hσ k ⟨(toUnit K).app k s, t.app k s⟩).symm
  · rfl

/-- The `K`-simplex of `map_{Σ₀}(S⁰, X_{0+n})` of a map `f : K → X_{0+n}`. -/
def s0Map (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) {K : SSet.{u}} (f : K ⟶ X.X (0 + n)) :
    EquivariantMap sphereZero.{u} X n K where
  app := ext0 (X.base (0 + n)) f
  base := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨u, s⟩ => ?_)
    exact congrArg (fun y => (X.base (0 + n)).app k y) (Subsingleton.elim _ _)
  equivariant γ := by
    obtain rfl : γ = 1 := Subsingleton.elim _ _
    have h1 : sphereZero.{u}.right.ρ 1 = 𝟙 _ := map_one _
    have h2 : (X.act (0 + n) (Equiv.Perm.blockSum 0 n (1, 1))).hom = 𝟙 _ := by
      rw [show ((1 : Equiv.Perm (Fin 0)), (1 : Equiv.Perm (Fin n))) = 1 from rfl, map_one,
        map_one]
      try rfl
    rw [h1, h2, id_whiskerRight]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

theorem ext0_incl (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) {K : SSet.{u}}
    (H : EquivariantMap sphereZero.{u} X n K) :
    ext0 (X.base (0 + n)) (incl K ≫ H.app) = H.app := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨⟨v⟩, s⟩ => ?_)
  cases v
  · exact (congrArg (fun y => (X.base (0 + n)).app k y) (Subsingleton.elim _ _)).trans
      (elem H.base k ⟨(toUnit K).app k s, s⟩).symm
  · rfl

/-- `X_{0+n} ≅ map_{Σ₀}(S⁰, X_{0+n})`, a simplex `x` going to `(true, s) ↦ x ∘ s`. -/
def s0Iso (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) :
    X.X (0 + n) ≅ equivariantMapping sphereZero.{u} X n where
  hom :=
    { app j := TypeCat.ofHom fun x => s0Map X n (SSet.yonedaEquiv.symm x)
      naturality j j' θ := ConcreteCategory.hom_ext _ _ fun x => EquivariantMap.ext <| by
        change ext0 _ (SSet.yonedaEquiv.symm ((X.X (0 + n)).map θ x)) =
          (boolSSet.{u} ◁ SSet.stdSimplex.map θ.unop) ≫ ext0 _ (SSet.yonedaEquiv.symm x)
        rw [whiskerLeft_ext0, SSet.yonedaEquiv_symm_naturality_left]
        rfl }
  inv :=
    { app j := TypeCat.ofHom fun H => SSet.yonedaEquiv (incl _ ≫ H.app)
      naturality j j' θ := ConcreteCategory.hom_ext _ _ fun H => by
        change SSet.yonedaEquiv (incl _ ≫ (boolSSet.{u} ◁ SSet.stdSimplex.map θ.unop) ≫ H.app) =
          (X.X (0 + n)).map θ.unop.op (SSet.yonedaEquiv (incl _ ≫ H.app))
        rw [SSet.yonedaEquiv_naturality]
        exact congrArg SSet.yonedaEquiv (incl_naturality (SSet.stdSimplex.map θ.unop) H.app) }
  hom_inv_id := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun x => by
    change SSet.yonedaEquiv (incl _ ≫ ext0 _ (SSet.yonedaEquiv.symm x)) = x
    rw [incl_ext0, Equiv.apply_symm_apply])
  inv_hom_id := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun H =>
    EquivariantMap.ext <| by
      change ext0 _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (incl _ ≫ H.app))) = H.app
      rw [Equiv.symm_apply_apply]
      exact ext0_incl X n H)

theorem base_cast (X : SSet.SymmetricSpectrum.{u}) {a c : ℕ} (h : a = c) :
    X.base a ≫ eqToHom (congrArg X.X h) = X.base c := by
  subst h; exact Category.comp_id _

theorem act_cast (X : SSet.SymmetricSpectrum.{u}) {a c : ℕ} (h : a = c)
    (τ : Equiv.Perm (Fin a)) : (X.act a τ).hom ≫ eqToHom (congrArg X.X h) =
      eqToHom (congrArg X.X h) ≫ (X.act c ((finCongr h).permCongr τ)).hom := by
  subst h
  rw [eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

theorem σ_cast (X : SSet.SymmetricSpectrum.{u}) {a c : ℕ} (h : a = c) :
    X.σ a ≫ eqToHom (congrArg X.X (congrArg (· + 1) h)) =
      (eqToHom (congrArg X.X h) ▷ Δ[1]) ≫ X.σ c := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, id_whiskerRight, Category.id_comp]

theorem blockSum_zero_left (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.blockSum 0 n (1, τ) = (finCongr (Nat.zero_add n).symm).permCongr τ := by
  ext i
  refine Fin.addCases (fun i => i.elim0) (fun i => ?_) i
  simp only [Equiv.Perm.blockSum, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
    finSumFinEquiv_symm_apply_natAdd]
  simp

theorem yonedaEquiv_symm_comp {Z Z' : SSet.{u}} {j : SimplexCategoryᵒᵖ} (x : Z.obj j)
    (g : Z ⟶ Z') : SSet.yonedaEquiv.symm (g.app j x) = SSet.yonedaEquiv.symm x ≫ g :=
  SSet.yonedaEquiv.symm_apply_eq.2 (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])

theorem yonedaEquiv_symm_pair {Z Z' : SSet.{u}} {j : SimplexCategoryᵒᵖ} (x : Z.obj j)
    (t : (Δ[1] : SSet.{u}).obj j) (σ : Z ⊗ Δ[1] ⟶ Z') :
    SSet.yonedaEquiv.symm (σ.app j ⟨x, t⟩) =
      lift (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm t) ≫ σ :=
  SSet.yonedaEquiv.symm_apply_eq.2 (by
    rw [SSet.yonedaEquiv_comp]
    exact congrArg (σ.app j) (Prod.ext (SSet.yonedaEquiv.apply_symm_apply x).symm
      (SSet.yonedaEquiv.apply_symm_apply t).symm))

/-- The level isomorphism `X_n ≅ X_{0+n} ≅ map_{Σ₀}(S⁰, X_{0+n})`. -/
def level (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) :
    X.X n ≅ equivariantMapping sphereZero.{u} X n :=
  eqToIso (congrArg X.X (Nat.zero_add n).symm) ≪≫ s0Iso X n

/-- `⊳⁰(S⁰, X) = X^{S⁰} = X`: the equivariant function spectrum of `m = 0`, `L = S⁰`, carried by
`X` itself, level `n` identified with `map_{Σ₀}(S⁰, X_{0+n})` by `x ↦ ((true, s) ↦ x ∘ s)`. -/
def functionSpectrumSphereZero (X : SSet.SymmetricSpectrum.{u}) :
    EquivariantFunctionSpectrum sphereZero.{u} X where
  obj := X
  level := level X
  base n j x := by
    change ext0 _ (SSet.yonedaEquiv.symm
      ((X.base n ≫ eqToHom (congrArg X.X (Nat.zero_add n).symm)).app j x)) = _
    rw [base_cast X (Nat.zero_add n).symm, yonedaEquiv_symm_comp]
    exact ext0_const _ _
  act n τ j x := by
    have e : ((X.act n τ).hom ≫ eqToHom (congrArg X.X (Nat.zero_add n).symm)).app j x =
        (X.act (0 + n) (Equiv.Perm.blockSum 0 n (1, τ))).hom.app j
          ((eqToHom (congrArg X.X (Nat.zero_add n).symm)).app j x) := by
      rw [act_cast X (Nat.zero_add n).symm τ, ← blockSum_zero_left]
      rfl
    change ext0 _ (SSet.yonedaEquiv.symm (((X.act n τ).hom ≫
      eqToHom (congrArg X.X (Nat.zero_add n).symm)).app j x)) =
      ext0 _ (SSet.yonedaEquiv.symm ((eqToHom (congrArg X.X (Nat.zero_add n).symm)).app j x)) ≫ _
    rw [e, yonedaEquiv_symm_comp, ext0_comp, X.act_base]
  σ n j x t := by
    change ext0 _ (SSet.yonedaEquiv.symm ((X.σ n ≫ eqToHom (congrArg X.X
      (congrArg (· + 1) (Nat.zero_add n).symm))).app j ⟨x, t⟩)) = _
    rw [σ_cast X (Nat.zero_add n).symm, NatTrans.comp_app]
    change ext0 _ (SSet.yonedaEquiv.symm ((X.σ (0 + n)).app j
      ⟨(eqToHom (congrArg X.X (Nat.zero_add n).symm)).app j x, t⟩)) = _
    rw [yonedaEquiv_symm_pair]
    exact ext0_lift _ _ _ (X.σ_base (0 + n)) _ _

theorem blockSum_zero_right (m : ℕ) (γ : Equiv.Perm (Fin m)) :
    Equiv.Perm.blockSum m 0 (γ, 1) = γ := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => i.elim0) i
  simp only [Equiv.Perm.blockSum, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
    finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- The tautological `K`-simplex of `map_{Σm}(X_m, X_{m+0})`: the projection `X_m × K → X_m`,
i.e. the identity of `X_m` (with its `Σm`-action and basepoint) as an equivariant based map. -/
def tautological (X : SSet.SymmetricSpectrum.{u}) (m : ℕ) (K : SSet.{u}) :
    EquivariantMap ((evaluation m).obj X) X 0 K where
  app := fst _ _
  base := by
    change (X.base m ▷ K) ≫ fst _ _ = toUnit _ ≫ X.base m
    rw [whiskerRight_fst]
    exact congrArg (· ≫ X.base m) (toUnit_unique _ _)
  equivariant γ := by
    change ((X.act m γ).hom ▷ K) ≫ fst _ _ =
      fst _ _ ≫ (X.act m (Equiv.Perm.blockSum m 0 (γ, 1))).hom
    rw [whiskerRight_fst, blockSum_zero_right]

/-- The identity of `S²`, with its `Σ₂`-action permuting the two circle coordinates, as a vertex
of `map_{Σ₂}(S², S_{2+0})` for the simplicial sphere spectrum `S`.
See more: Schwede, Symmetric spectra, Example 3.32. -/
def sphereTautological :
    EquivariantMap ((evaluation 2).obj sphereSpectrum.{u}) sphereSpectrum.{u} 0 Δ[0] :=
  tautological sphereSpectrum.{u} 2 Δ[0]

/-- The vertex `sphereTautological` is the projection `S² × Δ[0] → S²`. -/
theorem sphereTautological_app : sphereTautological.{u}.app = fst _ _ := rfl

/-- `⊳⁰(S⁰, S) = S^{S⁰} = S` for the simplicial sphere spectrum `S`: levels
`Sⁿ ≅ map_{Σ₀}(S⁰, S_{0+n})`, basepoint, `Σn`-action and structure maps those of `S`.
See more: Schwede, Symmetric spectra, Example 3.32 (`⊳⁰(L, X) = X^L`) and Example 3.6. -/
def sphereFunctionSpectrum : EquivariantFunctionSpectrum sphereZero.{u} sphereSpectrum.{u} :=
  functionSpectrumSphereZero sphereSpectrum.{u}

/-- The spectrum carrying `sphereFunctionSpectrum` is the sphere spectrum itself. -/
theorem sphereFunctionSpectrum_obj : sphereFunctionSpectrum.{u}.obj = sphereSpectrum.{u} := rfl

end

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Skeleton
