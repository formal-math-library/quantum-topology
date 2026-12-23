import Canon.AlgebraicTopology.Spectrum.Symmetric.Truncation.CoSemifree

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet.SymmetricSpectrum

/-- The transport `X_a = X_b` along `a = b` carries the `Σ_a`-action to the `Σ_b`-action:
`e_*(γ · z) = ((finCongr e).permCongr γ) · e_* z`.

See more: Schwede, Symmetric spectra, Example 4.2, pdf pp. 61–62.
Catalogue: ht-con-co-semifree-symmetric-spectrum-generated-by-l. -/
theorem levelCast_act_apply (X : SSet.SymmetricSpectrum.{u}) {a b : ℕ} (e : a = b)
    (g : Equiv.Perm (Fin a)) (j : SimplexCategoryᵒᵖ) (z : (X.X a).obj j) :
    (eqToHom (congrArg X.X e)).app j ((X.act a g).hom.app j z) =
      (X.act b ((finCongr e).permCongr g)).hom.app j ((eqToHom (congrArg X.X e)).app j z) := by
  subst e
  rw [show (finCongr (rfl : a = a)).permCongr g = g from Equiv.ext fun _ => rfl]
  rfl

/-- The transport `X_a = X_b` along `a = b` carries the basepoint to the basepoint.

See more: Schwede, Symmetric spectra, Example 4.2, pdf pp. 61–62.
Catalogue: ht-con-co-semifree-symmetric-spectrum-generated-by-l. -/
theorem levelCast_base_apply (X : SSet.SymmetricSpectrum.{u}) {a b : ℕ} (e : a = b)
    (j : SimplexCategoryᵒᵖ) :
    (eqToHom (congrArg X.X e)).app j ((X.base a).app j PUnit.unit) =
      (X.base b).app j PUnit.unit := by
  subst e
  rfl

/-- The transport `X_a = X_b` along `a = b` commutes with the structure maps:
`σ_b(e_* z, t) = e_*(σ_a(z, t))`.

See more: Schwede, Symmetric spectra, Example 4.2, pdf pp. 61–62.
Catalogue: ht-con-co-semifree-symmetric-spectrum-generated-by-l. -/
theorem levelCast_σ_apply (X : SSet.SymmetricSpectrum.{u}) {a b : ℕ} (e : a = b)
    (j : SimplexCategoryᵒᵖ) (z : (X.X a).obj j) (t : (Δ[1] : SSet.{u}).obj j) :
    (X.σ b).app j ⟨(eqToHom (congrArg X.X e)).app j z, t⟩ =
      (eqToHom (congrArg X.X (congrArg (· + 1) e))).app j ((X.σ a).app j ⟨z, t⟩) := by
  subst e
  rfl

/-- `σᵏ(σ(x, t), w) = σᵏ⁺¹(x, (t, w))`: the iterated structure map out of level `n + 1`, applied to
`σ(x, t)`, is the iterated structure map out of level `n` with `t` put first, up to the transport
along `n + 1 + k = n + (k + 1)`.

See more: Schwede, Symmetric spectra, Example 4.2, pdf pp. 61–62.
Catalogue: ht-con-co-semifree-symmetric-spectrum-generated-by-l. -/
theorem iterStructureMap_σ_cons (X : SSet.SymmetricSpectrum.{u}) (n : ℕ)
    (j : SimplexCategoryᵒᵖ) : ∀ (k : ℕ) (x : (X.X n).obj j) (t : (Δ[1] : SSet.{u}).obj j)
    (w : Fin k → (Δ[1] : SSet.{u}).obj j),
    (eqToHom (congrArg X.X (show n + 1 + k = n + (k + 1) by omega))).app j
        (iterStructureMap X.σ (n + 1) j k ((X.σ n).app j ⟨x, t⟩) w) =
      iterStructureMap X.σ n j (k + 1) x
        (Fin.cons (α := fun _ => (Δ[1] : SSet.{u}).obj j) t w) := by
  intro k
  induction k with
  | zero => intro x t w; rfl
  | succ k ih =>
    intro x t w
    have h1 : (Fin.init (Fin.cons (α := fun _ => (Δ[1] : SSet.{u}).obj j) t w)) =
        Fin.cons (α := fun _ => (Δ[1] : SSet.{u}).obj j) t (Fin.init w) := by
      funext c
      refine Fin.cases ?_ (fun c => ?_) c <;> rfl
    change (eqToHom (congrArg X.X (show n + 1 + (k + 1) = n + (k + 1 + 1) by omega))).app j
        ((X.σ (n + 1 + k)).app j
          ⟨iterStructureMap X.σ (n + 1) j k ((X.σ n).app j ⟨x, t⟩) (Fin.init w), w (Fin.last k)⟩) =
      (X.σ (n + (k + 1))).app j
        ⟨iterStructureMap X.σ n j (k + 1) x
          (Fin.init (Fin.cons (α := fun _ => (Δ[1] : SSet.{u}).obj j) t w)), w (Fin.last k)⟩
    rw [h1, ← ih x t (Fin.init w), levelCast_σ_apply]
    omega

/-- `σᵏ(σ(x, t), w) = σ^{k₁}(x, (t, w))` for `k + 1 = k₁`, both sides carried to a common level
`N`; the form in which the unit of `ev_m ⊣ P_m` uses it (`k₁ = m − n`, `N = m`).

See more: Schwede, Symmetric spectra, Example 4.2, pdf pp. 61–62.
Catalogue: ht-con-co-semifree-symmetric-spectrum-generated-by-l. -/
theorem iterStructureMap_σ_cons_cast (X : SSet.SymmetricSpectrum.{u}) (n k : ℕ) {k₁ N : ℕ}
    (hk : k + 1 = k₁) (e₁ : n + 1 + k = N) (e₀ : n + k₁ = N) (j : SimplexCategoryᵒᵖ)
    (x : (X.X n).obj j) (t : (Δ[1] : SSet.{u}).obj j) (w : Fin k → (Δ[1] : SSet.{u}).obj j) :
    (eqToHom (congrArg X.X e₁)).app j
        (iterStructureMap X.σ (n + 1) j k ((X.σ n).app j ⟨x, t⟩) w) =
      (eqToHom (congrArg X.X e₀)).app j (iterStructureMap X.σ n j k₁ x
        (fun c => Fin.cons (α := fun _ => (Δ[1] : SSet.{u}).obj j) t w (Fin.cast hk.symm c))) := by
  subst hk
  subst e₀
  exact iterStructureMap_σ_cons X n j k x t w

/-- `σᵖ(x, v ∘ τ⁻¹) = (1 × τ) · σᵖ(x, v)`: the equivariance of `σᵖ` in the sphere coordinates
alone.

See more: Schwede, Symmetric spectra, Example 4.2, pdf pp. 61–62.
Catalogue: ht-con-co-semifree-symmetric-spectrum-generated-by-l. -/
theorem iterStructureMap_perm_right (X : SSet.SymmetricSpectrum.{u}) (n p : ℕ)
    (τ : Equiv.Perm (Fin p)) (j : SimplexCategoryᵒᵖ) (x : (X.X n).obj j)
    (v : Fin p → (Δ[1] : SSet.{u}).obj j) :
    iterStructureMap X.σ n j p x (fun i => v (τ.symm i)) =
      (X.act (n + p) (Equiv.Perm.blockSum n p (1, τ))).hom.app j
        (iterStructureMap X.σ n j p x v) := by
  have h := X.equivariant n p 1 τ j x v
  rw [map_one] at h
  exact h

/-- `σᵖ(γ · x, v) = (γ × 1) · σᵖ(x, v)`: the equivariance of `σᵖ` in the level coordinates alone.

See more: Schwede, Symmetric spectra, Example 4.2, pdf pp. 61–62.
Catalogue: ht-con-co-semifree-symmetric-spectrum-generated-by-l. -/
theorem iterStructureMap_perm_left (X : SSet.SymmetricSpectrum.{u}) (n p : ℕ)
    (γ : Equiv.Perm (Fin n)) (j : SimplexCategoryᵒᵖ) (x : (X.X n).obj j)
    (v : Fin p → (Δ[1] : SSet.{u}).obj j) :
    iterStructureMap X.σ n j p ((X.act n γ).hom.app j x) v =
      (X.act (n + p) (Equiv.Perm.blockSum n p (γ, 1))).hom.app j
        (iterStructureMap X.σ n j p x v) :=
  X.equivariant n p γ 1 j x v

/--
See more: Schwede, Symmetric spectra, Example 4.2, pdf pp. 61–62.
Catalogue: ht-con-co-semifree-symmetric-spectrum-generated-by-l. -/
theorem iterStructureMap_sub_self (X : SSet.SymmetricSpectrum.{u}) (m : ℕ)
    (j : SimplexCategoryᵒᵖ) (x : (X.X m).obj j) (w : Fin (m - m) → (Δ[1] : SSet.{u}).obj j) :
    (eqToHom (congrArg X.X (Nat.add_sub_cancel' (le_refl m)))).app j
      (iterStructureMap X.σ m j (m - m) x w) = x := by
  have key : ∀ (p : ℕ) (hp : p = 0) (e : m + p = m) (w : Fin p → (Δ[1] : SSet.{u}).obj j),
      (eqToHom (congrArg X.X e)).app j (iterStructureMap X.σ m j p x w) = x := by
    intro p hp
    subst hp
    intro e w
    rfl
  exact key (m - m) (Nat.sub_self m) (Nat.add_sub_cancel' (le_refl m)) w

/-- The iterated structure map `σᵖ : Xₙ ∧ Sᵖ → Xₙ₊ₚ` of a symmetric spectrum of simplicial sets as
a map of simplicial sets `Xₙ ⊗ Δ[1]ᵖ ⟶ Xₙ₊ₚ`, `(x, v) ↦ σᵖ(x, v)` (natural in the simplicial
degree).

See more: Schwede, Symmetric spectra, Example 4.2, pdf pp. 61–62.
Catalogue: ht-con-co-semifree-symmetric-spectrum-generated-by-l. -/
def iterStructureMapHom (X : SSet.SymmetricSpectrum.{u}) (n p : ℕ) :
    X.X n ⊗ sphereCube.{u} p ⟶ X.X (n + p) where
  app j := TypeCat.ofHom fun xw => iterStructureMap X.σ n j p xw.1 xw.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun xw =>
    (iterStructureMap_naturality X n θ p xw.1 xw.2).symm

/-- The `j`-simplex `η(x)` of `(P_m (ev_m X))ₙ = map_{1×Σ_{m−n}}(S^{m−n}, X_m)` attached
to a `j`-simplex `x` of `Xₙ`, `n ≤ m`: the map `(y, w) ↦ σ^{m−n}(y^* x, w)`, carried to level `m`
along `n + (m − n) = m`. It is based (`σᵖ` kills the fat boundary) and `(1 × Σ_{m−n})`-equivariant
(the equivariance of `σᵖ` in the sphere coordinates).

See more: Schwede, Symmetric spectra, Example 4.2, pdf pp. 61–62.
Catalogue: ht-con-co-semifree-symmetric-spectrum-generated-by-l. -/
def coSemifreeUnitSimplex (X : SSet.SymmetricSpectrum.{u}) (m n : ℕ) (h : n ≤ m)
    (j : SimplexCategoryᵒᵖ) (x : (X.X n).obj j) :
    EquivSphereMapSimplex ((evaluation.{u} m).obj X) (m - n) (tailPerm h) j :=
  ⟨(SSet.yonedaEquiv.symm x ▷ sphereCube.{u} (m - n)) ≫ iterStructureMapHom X n (m - n) ≫
      eqToHom (congrArg X.X (Nat.add_sub_cancel' h)),
    fun i y v hv =>
      (congrArg (fun z => (eqToHom (congrArg X.X (Nat.add_sub_cancel' h))).app i z)
        (iterStructureMap_fatBoundary X n i (m - n) ((SSet.yonedaEquiv.symm x).app i y) v
          hv)).trans (levelCast_base_apply X (Nat.add_sub_cancel' h) i),
    fun π i y v =>
      (congrArg (fun z => (eqToHom (congrArg X.X (Nat.add_sub_cancel' h))).app i z)
        (iterStructureMap_perm_right X n (m - n) π i ((SSet.yonedaEquiv.symm x).app i y)
          v)).trans
        (levelCast_act_apply X (Nat.add_sub_cancel' h) (Equiv.Perm.blockSum n (m - n) (1, π)) i
          _)⟩

/-- The level-`n` component `Xₙ ⟶ (P_m (ev_m X))ₙ` of the unit, `x ↦ η(x)` for `n ≤ m`
and the map to the point above `m`.

See more: Schwede, Symmetric spectra, Example 4.2, pdf pp. 61–62.
Catalogue: ht-con-co-semifree-symmetric-spectrum-generated-by-l. -/
def coSemifreeUnitLevel (X : SSet.SymmetricSpectrum.{u}) (m n : ℕ) :
    X.X n ⟶ coSemifreeLevel m ((evaluation.{u} m).obj X) n where
  app j := TypeCat.ofHom fun x h => coSemifreeUnitSimplex X m n h.down j x
  naturality j j' θ := ConcreteCategory.hom_ext _ _ fun x => funext fun h => Subtype.ext (by
    change (SSet.yonedaEquiv.symm ((X.X n).map θ x) ▷ sphereCube.{u} (m - n)) ≫
        iterStructureMapHom X n (m - n) ≫ eqToHom (congrArg X.X (Nat.add_sub_cancel' h.down)) =
      (SSet.stdSimplex.map θ.unop ▷ sphereCube.{u} (m - n)) ≫
        (SSet.yonedaEquiv.symm x ▷ sphereCube.{u} (m - n)) ≫ iterStructureMapHom X n (m - n) ≫
          eqToHom (congrArg X.X (Nat.add_sub_cancel' h.down))
    rw [← comp_whiskerRight_assoc, SSet.yonedaEquiv_symm_naturality_left]
    rfl)

/-- The unit `η : X ⟶ P_m (ev_m X)` of `ev_m ⊣ P_m` (Example 4.2) as a map of symmetric spectra:
a `j`-simplex `x` of `Xₙ`, `n ≤ m`, goes to the `(1 × Σ_{m−n})`-equivariant based map
`Δ[j]₊ ∧ S^{m−n} → X_m`, `(y, w) ↦ σ^{m−n}(y^* x, w)`. It is based, `Σₙ`-equivariant (for the
action on `P_m` restricted along `Σₙ × 1 ≤ Σₘ`) and commutes with the structure maps
(`σ^{m−n−1}(σ(x, t), w) = σ^{m−n}(x, (t, w))`, and `σ` of `P_m` evaluates in the first sphere
coordinate). Not claimed here: its naturality in `X` and the triangle identities.
The print gives neither unit nor counit; this map is forced by the level formula.
The source asserts the adjunction and constructs P_m; it prints neither this map nor a proof;
the map is the one the level formula forces.
See more: Schwede, Symmetric spectra, Example 4.2, pdf pp. 61–62.
Catalogue: ht-con-co-semifree-symmetric-spectrum-generated-by-l. -/
def coSemifreeUnit (X : SSet.SymmetricSpectrum.{u}) (m : ℕ) :
    X ⟶ coSemifreeObj m ((evaluation.{u} m).obj X) where
  app n := coSemifreeUnitLevel X m n
  base n := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun z => funext fun h =>
    Subtype.ext (NatTrans.ext (funext fun i => ConcreteCategory.hom_ext _ _ fun yv => by
      obtain ⟨y, v⟩ := yv
      have hb : (SSet.yonedaEquiv.symm ((X.base n).app j z)).app i y =
          (X.base n).app i PUnit.unit :=
        congrArg (fun g => g.app i y) (SSet.yonedaEquiv_symm_comp (n := j.unop) z (X.base n)).symm
      change (eqToHom (congrArg X.X (Nat.add_sub_cancel' h.down))).app i
        (iterStructureMap X.σ n i (m - n) ((SSet.yonedaEquiv.symm ((X.base n).app j z)).app i y)
          v) = (X.base m).app i PUnit.unit
      exact (congrArg (fun z => (eqToHom (congrArg X.X (Nat.add_sub_cancel' h.down))).app i
          (iterStructureMap X.σ n i (m - n) z v)) hb).trans
        ((congrArg (fun z => (eqToHom (congrArg X.X (Nat.add_sub_cancel' h.down))).app i z)
          (iterStructureMap_base X n i (m - n) v)).trans
            (levelCast_base_apply X (Nat.add_sub_cancel' h.down) i)))))
  act n γ := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun x => funext fun h =>
    Subtype.ext (NatTrans.ext (funext fun i => ConcreteCategory.hom_ext _ _ fun yv => by
      obtain ⟨y, v⟩ := yv
      have ha : (SSet.yonedaEquiv.symm ((X.act n γ).hom.app j x)).app i y =
          (X.act n γ).hom.app i ((SSet.yonedaEquiv.symm x).app i y) :=
        congrArg (fun g => g.app i y)
          (SSet.yonedaEquiv_symm_comp (n := j.unop) x (X.act n γ).hom).symm
      change (eqToHom (congrArg X.X (Nat.add_sub_cancel' h.down))).app i
          (iterStructureMap X.σ n i (m - n)
            ((SSet.yonedaEquiv.symm ((X.act n γ).hom.app j x)).app i y) v) =
        (X.act m (headPerm h.down γ)).hom.app i
          ((eqToHom (congrArg X.X (Nat.add_sub_cancel' h.down))).app i
            (iterStructureMap X.σ n i (m - n) ((SSet.yonedaEquiv.symm x).app i y) v))
      exact (congrArg (fun z => (eqToHom (congrArg X.X (Nat.add_sub_cancel' h.down))).app i
          (iterStructureMap X.σ n i (m - n) z v)) ha).trans
        ((congrArg (fun z => (eqToHom (congrArg X.X (Nat.add_sub_cancel' h.down))).app i z)
          (iterStructureMap_perm_left X n (m - n) γ i _ v)).trans
            (levelCast_act_apply X (Nat.add_sub_cancel' h.down)
              (Equiv.Perm.blockSum n (m - n) (γ, 1)) i _)))))
  σ n := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun xt => funext fun h =>
    Subtype.ext (NatTrans.ext (funext fun i => ConcreteCategory.hom_ext _ _ fun yw => by
      obtain ⟨x, t⟩ := xt
      obtain ⟨y, w⟩ := yw
      have hk : m - (n + 1) + 1 = m - n := by have := h.down; omega
      have hs : (SSet.yonedaEquiv.symm ((X.σ n).app j ⟨x, t⟩)).app i y =
          (X.σ n).app i ⟨(SSet.yonedaEquiv.symm x).app i y, (SSet.yonedaEquiv.symm t).app i y⟩ :=
        congrArg (fun g => g.app i y) (SSet.yonedaEquiv_symm_comp (n := j.unop)
          (⟨x, t⟩ : (X.X n ⊗ Δ[1]).obj j) (X.σ n)).symm
      change (eqToHom (congrArg X.X (Nat.add_sub_cancel' h.down))).app i
          (iterStructureMap X.σ (n + 1) i (m - (n + 1))
            ((SSet.yonedaEquiv.symm ((X.σ n).app j ⟨x, t⟩)).app i y) w) =
        (eqToHom (congrArg X.X (Nat.add_sub_cancel' (Nat.le_of_succ_le h.down)))).app i
          (iterStructureMap X.σ n i (m - n) ((SSet.yonedaEquiv.symm x).app i y)
            (fun c => Fin.cons (α := fun _ => (Δ[1] : SSet.{u}).obj i)
              ((SSet.yonedaEquiv.symm t).app i y) w (Fin.cast hk.symm c)))
      exact (congrArg (fun z => (eqToHom (congrArg X.X (Nat.add_sub_cancel' h.down))).app i
          (iterStructureMap X.σ (n + 1) i (m - (n + 1)) z w)) hs).trans
        (iterStructureMap_σ_cons_cast X n (m - (n + 1)) hk (Nat.add_sub_cancel' h.down)
          (Nat.add_sub_cancel' (Nat.le_of_succ_le h.down)) i _ _ w))))

/-- `Σₘ × 1 ≤ Σₘ` is the identity: `headPerm le_rfl γ = γ`.

See more: Schwede, Symmetric spectra, Example 4.2, pdf pp. 61–62.
Catalogue: ht-con-co-semifree-symmetric-spectrum-generated-by-l. -/
theorem headPerm_self {m : ℕ} (γ : Equiv.Perm (Fin m)) : headPerm (le_refl m) γ = γ :=
  Equiv.ext fun c => Fin.ext (by rw [headPerm_apply_val, dif_pos c.2])

/-- The level-`m` component `(P_m L)ₘ = map(S^{m−m}, L) ⟶ L` of the counit: a `j`-simplex
`f` goes to its value at the identity simplex of `Δ[j]` and the empty tuple (`m − m = 0`).

See more: Schwede, Symmetric spectra, Example 4.2, pdf pp. 61–62.
Catalogue: ht-con-co-semifree-symmetric-spectrum-generated-by-l. -/
def coSemifreeCounitLevel (m : ℕ) (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))) :
    coSemifreeLevel m L m ⟶ L.right.V where
  app j := TypeCat.ofHom fun z =>
    (z ⟨le_refl m⟩).1.app j (SSet.yonedaEquiv (𝟙 _), fun c => absurd c.2 (by omega))
  naturality j j' θ := ConcreteCategory.hom_ext _ _ fun z => by
    change (z ⟨le_refl m⟩).1.app j' ((SSet.stdSimplex.map θ.unop).app j'
        (SSet.yonedaEquiv (𝟙 _)), fun c => absurd c.2 (by omega)) =
      L.right.V.map θ ((z ⟨le_refl m⟩).1.app j (SSet.yonedaEquiv (𝟙 _),
        fun c => absurd c.2 (by omega)))
    refine Eq.trans ?_ (NatTrans.naturality_apply (z ⟨le_refl m⟩).1 θ
      ((SSet.yonedaEquiv (𝟙 _), fun c => absurd c.2 (by omega)) :
        (SSet.stdSimplex.obj j.unop ⊗ sphereCube.{u} (m - m)).obj j))
    refine congrArg ((z ⟨le_refl m⟩).1.app j') (Prod.ext ?_ (funext fun c => absurd c.2 (by omega)))
    exact (SSet.yonedaEquiv_naturality θ.unop (𝟙 _)).symm

/-- The counit `ε : ev_m (P_m L) ⟶ L` of `ev_m ⊣ P_m` (Example 4.2), a map of based
`Σₘ`-simplicial sets: `(P_m L)ₘ = map(S⁰, L) → L`, evaluation at the identity simplex and the
empty tuple. It is `Σₘ`-equivariant because the action on `(P_m L)ₘ` is restricted along
`Σₘ × 1 = Σₘ`. Not claimed here: its naturality in `L` and the triangle identities.
The print gives neither unit nor counit; this map is forced by the level formula.
The source asserts the adjunction and constructs P_m; it prints neither this map nor a proof;
the map is the one the level formula forces.
See more: Schwede, Symmetric spectra, Example 4.2, pdf pp. 61–62.
Catalogue: ht-con-co-semifree-symmetric-spectrum-generated-by-l. -/
def coSemifreeCounit (m : ℕ) (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))) :
    (evaluation.{u} m).obj (coSemifreeObj m L) ⟶ L :=
  Under.homMk ⟨coSemifreeCounitLevel m L, fun g => NatTrans.ext (funext fun j =>
      ConcreteCategory.hom_ext _ _ fun z => by
        change (L.right.ρ (headPerm (le_refl m) g)).app j ((z ⟨le_refl m⟩).1.app j
            (SSet.yonedaEquiv (𝟙 _), fun c => absurd c.2 (by omega))) =
          (L.right.ρ g).app j ((z ⟨le_refl m⟩).1.app j
            (SSet.yonedaEquiv (𝟙 _), fun c => absurd c.2 (by omega)))
        rw [headPerm_self])⟩
    (Action.Hom.ext (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)))

end SSet.SymmetricSpectrum
