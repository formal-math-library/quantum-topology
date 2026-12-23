import Canon.AlgebraicTopology.Spectrum.Symmetric.Triple
import Canon.AlgebraicTopology.Spectrum.Symmetric.Triple.Sanity

universe u

open CategoryTheory MonoidalCategory Simplicial SSet.SymmetricRingSpectrum

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Triple

variable (M : Type u) [Monoid M] (R : SSet.SymmetricRingSpectrum.{u})

/-- `M₊ ∧ −` on a pointed map, on representatives: `[m, x] ↦ [m, f x]`. -/
theorem smash_map_mk {K L : Pointed.{u}} (f : K ⟶ L) (m : M) (x : K) :
    ((Pointed.monoidSmash M).map f).toFun (Quot.mk _ (m, x) : Pointed.SmashPlus M K) =
      (Quot.mk _ (m, f.toFun x) : Pointed.SmashPlus M L) :=
  congrArg (Quot.mk _) (Prod.ext (mul_one m) rfl)

/-- The pointed map `(Rₙ)ₖ → (Rₙ)ₖ'` of a simplicial operator. -/
def levelHom (n : ℕ) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    R.levelPt n k ⟶ R.levelPt n k' :=
  ⟨fun y => (R.R n).map θ y, (NatTrans.naturality_apply (R.base n) θ PUnit.unit).symm⟩

/-- The pointed map `(Rₙ)ₖ → (Rₙ)ₖ` of a based self-map of `Rₙ`. -/
def levelEnd (n : ℕ) (f : R.R n ⟶ R.R n) (hf : R.base n ≫ f = R.base n)
    (k : SimplexCategoryᵒᵖ) : R.levelPt n k ⟶ R.levelPt n k :=
  ⟨fun y => f.app k y, ConcreteCategory.congr_hom (NatTrans.congr_app hf k) PUnit.unit⟩

/-- The simplicial set `M₊ ∧ Rₙ`, `k ↦ M₊ ∧ (Rₙ)ₖ`. -/
def level (n : ℕ) : SSet.{u} where
  obj k := (Pointed.monoidSmash M).obj (R.levelPt n k)
  map θ := TypeCat.ofHom ((Pointed.monoidSmash M).map (levelHom R n θ)).toFun
  map_id k := by
    ext x
    induction x using Quot.ind with | mk p => ?_
    obtain ⟨m, y⟩ := p
    refine congrArg (Quot.mk _) (Prod.ext (mul_one m) ?_)
    simp [levelHom]
  map_comp θ θ' := by
    ext x
    induction x using Quot.ind with | mk p => ?_
    obtain ⟨m, y⟩ := p
    refine congrArg (Quot.mk _) (Prod.ext (by simp) ?_)
    simp [levelHom]

/-- `M₊ ∧ f` for a based self-map `f` of `Rₙ`. -/
def levelMap (n : ℕ) (f : R.R n ⟶ R.R n) (hf : R.base n ≫ f = R.base n) :
    level M R n ⟶ level M R n where
  app k := TypeCat.ofHom ((Pointed.monoidSmash M).map (levelEnd R n f hf k)).toFun
  naturality k k' θ := by
    ext x
    induction x using Quot.ind with | mk p => ?_
    obtain ⟨m, y⟩ := p
    refine congrArg (Quot.mk _) (Prod.ext (by simp) ?_)
    exact NatTrans.naturality_apply f θ y

/-- `M₊ ∧ −` preserves inverse pairs of based maps of `Rₙ`. -/
theorem levelMap_inv (n : ℕ) (f g : R.R n ⟶ R.R n) (hf : R.base n ≫ f = R.base n)
    (hg : R.base n ≫ g = R.base n) (hfg : f ≫ g = 𝟙 _) :
    levelMap M R n f hf ≫ levelMap M R n g hg = 𝟙 _ := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
  induction x using Quot.ind with | mk p => ?_
  obtain ⟨m, y⟩ := p
  exact congrArg (Quot.mk _) (Prod.ext (by simp) (ConcreteCategory.congr_hom
    (NatTrans.congr_app hfg k) y))

theorem base_comp_inv (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    R.base n ≫ (R.act n γ : R.R n ≅ R.R n).inv = R.base n := by
  conv_lhs => rw [← R.act_base n γ]
  rw [Category.assoc, Iso.hom_inv_id (R.act n γ : R.R n ≅ R.R n), Category.comp_id]

/-- `Σₙ` acting on `M₊ ∧ Rₙ` through its action on `Rₙ`. -/
def act (n : ℕ) : Equiv.Perm (Fin n) →* Aut (level M R n) where
  toFun γ :=
    { hom := levelMap M R n (R.act n γ : R.R n ≅ R.R n).hom (R.act_base n γ)
      inv := levelMap M R n (R.act n γ : R.R n ≅ R.R n).inv (base_comp_inv R n γ)
      hom_inv_id := levelMap_inv M R n _ _ _ _ (R.act n γ : R.R n ≅ R.R n).hom_inv_id
      inv_hom_id := levelMap_inv M R n _ _ _ _ (R.act n γ : R.R n ≅ R.R n).inv_hom_id }
  map_one' := by
    refine Iso.ext (NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_))
    induction x using Quot.ind with | mk p => ?_
    obtain ⟨m, y⟩ := p
    exact congrArg (Quot.mk _) (Prod.ext (by simp) (congrArg
      (fun e : Aut (R.R n) => (Iso.hom e).app k y) (map_one (R.act n))))
  map_mul' γ τ := by
    refine Iso.ext (NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_))
    induction x using Quot.ind with | mk p => ?_
    obtain ⟨m, y⟩ := p
    exact congrArg (Quot.mk _) (Prod.ext (by simp) (congrArg
      (fun e : Aut (R.R n) => (Iso.hom e).app k y) (map_mul (R.act n) γ τ)))

/-- The basepoint `[1, ∗]` of `M₊ ∧ Rₙ`. -/
def base (n : ℕ) : 𝟙_ SSet.{u} ⟶ level M R n where
  app k := TypeCat.ofHom fun _ => ((Pointed.monoidSmash M).obj (R.levelPt n k)).point
  naturality k k' θ := by
    ext
    exact ((Pointed.monoidSmash M).map (levelHom R n θ)).map_point.symm

/-- The multiplication `[m, x] ∧ [m', y] ↦ [m m', μ(x, y)]`, Schwede's `tripleMul`. -/
def mul (n m p : ℕ) (h : n + m = p) : level M R n ⊗ level M R m ⟶ level M R p where
  app k := TypeCat.ofHom fun xy =>
    tripleMul (Pointed.monoidSmash M) (TripleSanity.monoidSmash_reduced M) R n m p h k xy.1 xy.2
  naturality k k' θ := by
    ext ⟨x, y⟩
    induction x using Quot.ind with | mk a => ?_
    induction y using Quot.ind with | mk b => ?_
    obtain ⟨m₁, a⟩ := a
    obtain ⟨m₂, b⟩ := b
    refine congrArg (Quot.mk _) (Prod.ext (by simp) ?_)
    exact NatTrans.naturality_apply (R.μ n m p h) θ ⟨a, b⟩

/-- The unit `ι₀` followed by `η = [1, −]`. -/
def unit₀ : 𝟙_ SSet.{u} ⟶ level M R 0 where
  app k := TypeCat.ofHom fun u => ((Pointed.monoidSmash M).η.app (R.levelPt 0 k)).toFun
    (R.ι₀.app k u)
  naturality k k' θ := by
    ext u
    exact congrArg (Quot.mk _) (Prod.ext (by simp) (NatTrans.naturality_apply R.ι₀ θ u))

/-- The unit `ι₁` followed by `η = [1, −]`. -/
def unit₁ : Δ[1] ⟶ level M R 1 where
  app k := TypeCat.ofHom fun t => ((Pointed.monoidSmash M).η.app (R.levelPt 1 k)).toFun
    (R.ι₁.app k t)
  naturality k k' θ := by
    ext t
    exact congrArg (Quot.mk _) (Prod.ext (by simp) (NatTrans.naturality_apply R.ι₁ θ t))

/-- The monoid ring spectrum `M₊ ∧ R` (Schwede, Example 3.43) as a simplicial symmetric ring
spectrum: levels `M₊ ∧ Rₙ`, `μ([m, x], [m', y]) = [m m', μ(x, y)]`, units `[1, ι₀]`, `[1, ι₁]`. -/
def monoidRingSpectrum : SSet.SymmetricRingSpectrum.{u} where
  R := level M R
  base := base M R
  act := act M R
  act_base n γ := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ => ?_)
    exact ((Pointed.monoidSmash M).map _).map_point
  μ := mul M R
  μ_base_left n m p h := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨u, y⟩ => ?_)
    induction y using Quot.ind with | mk b => ?_
    obtain ⟨m₂, b⟩ := b
    exact Quot.sound ⟨ConcreteCategory.congr_hom (NatTrans.congr_app (R.μ_base_left n m p h) k)
      ⟨u, b⟩, rfl⟩
  μ_base_right n m p h := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, u⟩ => ?_)
    induction x using Quot.ind with | mk a => ?_
    obtain ⟨m₁, a⟩ := a
    exact Quot.sound ⟨ConcreteCategory.congr_hom (NatTrans.congr_app (R.μ_base_right n m p h) k)
      ⟨a, u⟩, rfl⟩
  μ_equivariant n m p h γ τ := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => ?_)
    induction x using Quot.ind with | mk a => ?_
    induction y using Quot.ind with | mk b => ?_
    obtain ⟨m₁, a⟩ := a
    obtain ⟨m₂, b⟩ := b
    exact congrArg (Quot.mk _) (Prod.ext (by simp) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (R.μ_equivariant n m p h γ τ) k) ⟨a, b⟩))
  ι₀ := unit₀ M R
  ι₁ := unit₁ M R
  ι₁_boundary := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun t => ?_)
    exact congrArg (Quot.mk _) (Prod.ext rfl (ConcreteCategory.congr_hom
      (NatTrans.congr_app R.ι₁_boundary k) t))
  μ_assoc n m p := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, y⟩, z⟩ => ?_)
    induction x using Quot.ind with | mk a => ?_
    induction y using Quot.ind with | mk b => ?_
    induction z using Quot.ind with | mk c => ?_
    obtain ⟨m₁, a⟩ := a
    obtain ⟨m₂, b⟩ := b
    obtain ⟨m₃, c⟩ := c
    exact congrArg (Quot.mk _) (Prod.ext (by simp [mul_assoc]) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (R.μ_assoc n m p) k) ⟨⟨a, b⟩, c⟩))
  μ_unit_left n := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨u, x⟩ => ?_)
    induction x using Quot.ind with | mk a => ?_
    obtain ⟨m₁, a⟩ := a
    exact congrArg (Quot.mk _) (Prod.ext (by simp) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (R.μ_unit_left n) k) ⟨u, a⟩))
  μ_unit_right n := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, u⟩ => ?_)
    induction x using Quot.ind with | mk a => ?_
    obtain ⟨m₁, a⟩ := a
    exact congrArg (Quot.mk _) (Prod.ext (by simp) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (R.μ_unit_right n) k) ⟨a, u⟩))
  μ_central n := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_)
    induction x using Quot.ind with | mk a => ?_
    obtain ⟨m₁, a⟩ := a
    exact congrArg (Quot.mk _) (Prod.ext (by simp) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (R.μ_central n) k) ⟨a, t⟩))

/-- The monoid ring spectrum `RM = M₊ ∧ R` as Schwede's triple `K ↦ M₊ ∧ K` evaluated on `R`
(Example 3.43): the levelwise bijections are identities. -/
def monoidRing : TripleEval (Pointed.monoidSmash M) R where
  reduced := TripleSanity.monoidSmash_reduced M
  toRing := monoidRingSpectrum M R
  level _ _ := Equiv.refl _
  level_map _ _ _ _ _ := rfl
  level_base _ _ := rfl
  level_act _ _ _ _ := rfl
  level_μ _ _ _ _ _ _ _ := rfl
  level_ι₀ _ := rfl
  level_ι₁ _ _ := rfl

/-- The spherical group ring `S[C₂]` of the cyclic group of order two (Schwede §7.3, third
bullet: the triple `K ↦ M₊ ∧ K` evaluated on the sphere spectrum, `(S[C₂])ₙ = C₂₊ ∧ Sⁿ`).
Catalogue: ht-con-spherical-monoid-ring. -/
def sphericalGroupRingC2 :
    TripleEval (Pointed.monoidSmash (Multiplicative (ZMod 2))) sphereSpectrum.{0} :=
  monoidRing (Multiplicative (ZMod 2)) sphereSpectrum.{0}

open Classical in
/-- `S[C₂]` is not the sphere spectrum: in `(S[C₂])₀ = C₂₊ ∧ S⁰` the two lifts `[g, ι₀]`,
`[1, ι₀]` of the unit `ι₀` are distinct (`g` the generator of `C₂`). -/
theorem sphericalGroupRingC2_level_zero_ne (k : SimplexCategoryᵒᵖ) :
    (Quot.mk _ (Multiplicative.ofAdd (1 : ZMod 2), sphereSpectrum.ι₀.app k PUnit.unit) :
      Pointed.SmashPlus _ (sphereSpectrum.{0}.levelPt 0 k)) ≠
      Quot.mk _ (1, sphereSpectrum.ι₀.app k PUnit.unit) := by
  intro h
  have hι : sphereSpectrum.{0}.ι₀.app k PUnit.unit ≠ (sphereSpectrum.{0}.levelPt 0 k).point :=
    Option.some_ne_none _
  have := congrArg (Quot.lift (fun p : Multiplicative (ZMod 2) × sphereSpectrum.{0}.levelPt 0 k =>
    if p.2 = (sphereSpectrum.{0}.levelPt 0 k).point then 1 else p.1)
    fun a b hab => by simp only [hab.1, hab.2, if_true]) h
  simp only [hι, if_false] at this
  exact absurd (congrArg Multiplicative.toAdd this) (by decide)

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Triple
