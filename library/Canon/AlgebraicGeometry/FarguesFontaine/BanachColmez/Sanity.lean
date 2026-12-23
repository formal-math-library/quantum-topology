import Canon.AlgebraicGeometry.FarguesFontaine.BanachColmez
import Canon.AlgebraicGeometry.FarguesFontaine.BeilinsonDrinfeld.Divisor

open CategoryTheory Opposite TensorProduct WittVector FarguesFontaine
open scoped Isocrystal

noncomputable section

namespace FarguesFontaineBanachColmezSanity

variable (p : ℕ) [Fact p.Prime]

/-- `φ = id` on `K(p, 𝔽_p)`, from `F = id` on `W(𝔽_p)`. -/
theorem frobenius_zmod_eq (a : K(p, ZMod p)) : φ(p, ZMod p) a = a := by
  have h : frobeniusEquiv p (ZMod p) = RingEquiv.refl _ := RingEquiv.ext (frobenius_zmodp p)
  change IsFractionRing.ringEquivOfRingEquiv (frobeniusEquiv p (ZMod p)) a = a
  rw [h, IsFractionRing.ringEquivOfRingEquiv_refl]; rfl

/-- `p ≠ 1` in `K(p, 𝔽_p)` (coefficient `0` of `p ∈ W(𝔽_p)` is `0`). -/
theorem natCast_ne_one : (p : K(p, ZMod p)) ≠ 1 := fun h => by
  have h' : algebraMap (WittVector p (ZMod p)) K(p, ZMod p) p = algebraMap _ _ 1 := by
    rw [map_natCast, map_one, h]
  have := congrArg (WittVector.coeff · 0) (IsFractionRing.injective _ _ h')
  simp [WittVector.coeff_p_zero] at this

instance (m : ℤ) : FiniteDimensional K(p, ZMod p) (StandardOneDimIsocrystal p (ZMod p) m) :=
  inferInstanceAs (FiniteDimensional K(p, ZMod p) K(p, ZMod p))

/-- For the topology `⊥` (only `⊤` covers) the sheafification of a subpresheaf is itself. -/
theorem sheafify_bot {C : Type*} [Category C] {F : Cᵒᵖ ⥤ Type*} (G : Subfunctor F) :
    G.sheafify ⊥ = G := by
  refine le_antisymm (fun U s hs => ?_) (G.le_sheafify ⊥)
  have h : G.sieveOfSection s (𝟙 U.unop) :=
    ((GrothendieckTopology.bot_covering).1 hs).symm ▸ trivial
  simpa using h

/-- The basis vector `1 ∈ D_m`. -/
def e1 (m : ℤ) : StandardOneDimIsocrystal p (ZMod p) m := (1 : K(p, ZMod p))

/-- The coordinate `R ⊗_K D_m ≃ R`, `r ⊗ c ↦ c • r`. -/
def coord (R : Type) [CommRing R] [Algebra K(p, ZMod p) R] (m : ℤ) :
    R ⊗[K(p, ZMod p)] StandardOneDimIsocrystal p (ZMod p) m ≃ₗ[K(p, ZMod p)] R :=
  (LinearEquiv.lTensor R (⟨⟨⟨fun c => c, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun c => c,
    fun _ => rfl, fun _ => rfl⟩ :
      StandardOneDimIsocrystal p (ZMod p) m ≃ₗ[K(p, ZMod p)] K(p, ZMod p))).trans
    (TensorProduct.rid K(p, ZMod p) R)

/-- The point of the one-point site. -/
abbrev pt : (Discrete PUnit.{1})ᵒᵖ := op ⟨PUnit.unit⟩

/-- `p` is invertible in `K(p, 𝔽_p)`. -/
instance : Invertible (p : K(p, ZMod p)) := invertibleOfNonzero (FractionRing.p_nonzero p (ZMod p))

/-- The family `K[X]` with `φ(X) = pX` (`φ = id` on `K`). -/
def polyFamily : YRingFamily p (ZMod p) (Discrete PUnit.{1}) where
  ring := (Functor.const _).obj (CommAlgCat.of K(p, ZMod p) (Polynomial K(p, ZMod p)))
  σ _ := (Polynomial.algEquivCMulXAddC (p : K(p, ZMod p)) 0).toRingEquiv
  σ_algebraMap _ a := ((Polynomial.algEquivCMulXAddC (p : K(p, ZMod p)) 0).commutes a).trans
    (congrArg (algebraMap _ (Polynomial K(p, ZMod p))) (frobenius_zmod_eq p a).symm)
  σ_natural _ _ := rfl

/-- The constant family `K` with `φ = id`. -/
def constFamily : YRingFamily p (ZMod p) (Discrete PUnit.{1}) where
  ring := (Functor.const _).obj (CommAlgCat.of K(p, ZMod p) K(p, ZMod p))
  σ _ := RingEquiv.refl _
  σ_algebraMap _ a := (frobenius_zmod_eq p a).symm
  σ_natural _ _ := rfl

/-- In the constant family `Φ = id` on `K ⊗ D_0`. -/
theorem constFamily_frob
    (y : (constFamily p).ring.obj pt ⊗[K(p, ZMod p)] StandardOneDimIsocrystal p (ZMod p) 0) :
    (ofIsocrystal ((constFamily p).σ pt) ((constFamily p).σ_algebraMap pt) _).frob y = y := by
  induction y using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul r c =>
    change r ⊗ₜ ((p : K(p, ZMod p)) ^ (0 : ℤ) • φ(p, ZMod p) c) = r ⊗ₜ c
    rw [zpow_zero, one_smul]
    exact congrArg (fun v : StandardOneDimIsocrystal p (ZMod p) 0 => r ⊗ₜ[K(p, ZMod p)] v)
      (frobenius_zmod_eq p c)
  | add y z hy hz => exact (map_add _ y z).trans (congrArg₂ (· + ·) hy hz)

/-- Inhabitant: `K[X]` with `φ(X) = pX` over `𝔽_2`. -/
theorem nonempty_yRingFamily : Nonempty (YRingFamily.{0, 0, 0} 2 (ZMod 2) (Discrete PUnit.{1})) :=
  ⟨polyFamily 2⟩

/-- Degenerate (decided): the empty space, `O(Y_∅) = 0`, is a family. -/
theorem nonempty_yRingFamily_zero :
    Nonempty (YRingFamily.{0, 0, 0} 2 (ZMod 2) (Discrete PUnit.{1})) :=
  ⟨{ ring := (Functor.const _).obj (CommAlgCat.of K(2, ZMod 2) PUnit.{1})
     σ := fun _ => RingEquiv.refl _
     σ_algebraMap := fun _ _ => Subsingleton.elim (α := PUnit.{1}) _ _
     σ_natural := fun _ _ => rfl }⟩

/-- The unit section `1 ∈ H⁰(X, O) = BC(O)(pt)` (`O = E(D_0)`). -/
theorem one_mem_absoluteBC : (1 ⊗ₜ e1 p 0 : Polynomial K(p, ZMod p) ⊗[K(p, ZMod p)] _) ∈
    ((polyFamily p).absoluteBC (StandardOneDimIsocrystal p (ZMod p) 0)).obj pt := by
  change _ = _
  apply (coord p _ 0).injective
  change ((p : K(p, ZMod p)) ^ (0 : ℤ) • φ(p, ZMod p) 1) • Polynomial.algEquivCMulXAddC
    (p : K(p, ZMod p)) 0 1 = (1 : K(p, ZMod p)) • (1 : Polynomial K(p, ZMod p))
  simp

/-- `X ∈ H⁰(X, O(1)) = PhiModule.sections (E(D_{-1}))`, as `φ(X) = pX`. -/
theorem X_mem_sections_O1 :
    (Polynomial.X ⊗ₜ e1 p (-1) : Polynomial K(p, ZMod p) ⊗[K(p, ZMod p)] _) ∈
    (ofIsocrystal ((polyFamily p).σ pt) ((polyFamily p).σ_algebraMap pt)
      (StandardOneDimIsocrystal p (ZMod p) (-1))).sections := by
  change _ = _
  apply (coord p _ (-1)).injective
  change ((p : K(p, ZMod p)) ^ (-1 : ℤ) • φ(p, ZMod p) 1) • Polynomial.algEquivCMulXAddC
    (p : K(p, ZMod p)) 0 Polynomial.X = (1 : K(p, ZMod p)) • Polynomial.X
  simp [Polynomial.smul_eq_C_mul, ← mul_assoc]
  rw [← map_natCast Polynomial.C, ← Polynomial.C_mul, inv_mul_cancel₀ (FractionRing.p_nonzero p _),
    map_one]

/-- Non-instance: `X ∉ BC(O)(pt)`: `φ(X) = pX ≠ X`. -/
theorem X_not_mem_absoluteBC :
    (Polynomial.X ⊗ₜ e1 p 0 : Polynomial K(p, ZMod p) ⊗[K(p, ZMod p)] _) ∉
    ((polyFamily p).absoluteBC (StandardOneDimIsocrystal p (ZMod p) 0)).obj pt := fun h => by
  have h1 := congrArg (coord p _ 0) (show _ = _ from h)
  change ((p : K(p, ZMod p)) ^ (0 : ℤ) • φ(p, ZMod p) 1) • Polynomial.algEquivCMulXAddC
    (p : K(p, ZMod p)) 0 Polynomial.X = (1 : K(p, ZMod p)) • Polynomial.X at h1
  have h2 := congrArg (Polynomial.coeff · 1) h1
  simp at h2
  exact natCast_ne_one p h2

/-- `X ∈ (BC(O(1)) \ {0})(pt)`: a nowhere-vanishing section of `O(1)`. -/
theorem X_mem_puncturedBC :
    (Polynomial.X ⊗ₜ e1 p (-1) : Polynomial K(p, ZMod p) ⊗[K(p, ZMod p)] _) ∈
    ((polyFamily p).puncturedBC (StandardOneDimIsocrystal p (ZMod p) (-1)) ⊤).obj pt := by
  refine ⟨X_mem_sections_O1 p, fun T g _ => ?_⟩
  obtain ⟨⟨⟩⟩ := T
  rw [Subsingleton.elim g (𝟙 _), op_id, CategoryTheory.Functor.map_id]
  intro h
  have h1 := congrArg (coord p _ (-1)) h
  rw [map_zero] at h1
  change (1 : K(p, ZMod p)) • (Polynomial.X : Polynomial K(p, ZMod p)) = 0 at h1
  simp at h1

/-- Non-instance: the zero section `0 ∉ (BC(O) \ {0})(pt)`. -/
theorem zero_not_mem_puncturedBC :
    (0 : Polynomial K(p, ZMod p) ⊗[K(p, ZMod p)] StandardOneDimIsocrystal p (ZMod p) 0) ∉
      ((polyFamily p).puncturedBC (StandardOneDimIsocrystal p (ZMod p) 0) ⊤).obj pt :=
  fun h => h.2 (𝟙 _) trivial (by rw [op_id, CategoryTheory.Functor.map_id]; rfl)

/-- `[1] ∈ (BC(O[1]) \ {0})(pt)`: `H¹ = K/(φ - 1)K = K` for `φ = id`, and `[1] ≠ 0`. -/
theorem mk_one_mem_puncturedBCOne :
    (QuotientAddGroup.mk (1 ⊗ₜ e1 p 0 : K(p, ZMod p) ⊗[K(p, ZMod p)] _) :
      PhiModule.firstCohomology (ofIsocrystal ((constFamily p).σ pt)
        ((constFamily p).σ_algebraMap pt) (StandardOneDimIsocrystal p (ZMod p) 0))) ∈
      ((constFamily p).puncturedBCOne (StandardOneDimIsocrystal p (ZMod p) 0) ⊤).obj pt := by
  intro T g _
  obtain ⟨⟨⟩⟩ := T
  rw [Subsingleton.elim g (𝟙 _), op_id, CategoryTheory.Functor.map_id]
  intro h
  obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff _).1 h
  have h1 : (1 : K(p, ZMod p)) • (1 : K(p, ZMod p)) = 0 := (congrArg (coord p _ 0)
    (hy.symm.trans (sub_eq_zero.2 (constFamily_frob p y)))).trans (map_zero _)
  simp at h1

/-- Non-instance: `0 ∉ (BC(O[1]) \ {0})(pt)`. -/
theorem zero_not_mem_puncturedBCOne :
    (0 : PhiModule.firstCohomology (ofIsocrystal ((constFamily p).σ pt)
        ((constFamily p).σ_algebraMap pt) (StandardOneDimIsocrystal p (ZMod p) 0))) ∉
      ((constFamily p).puncturedBCOne (StandardOneDimIsocrystal p (ZMod p) 0) ⊤).obj pt :=
  fun h => h (𝟙 _) trivial (by rw [op_id, CategoryTheory.Functor.map_id]; rfl)

/-- Degenerate (decided): with no geometric points (`P = ⊥`, the empty space) every section of
`BC(D)` is nowhere-vanishing: `BC(D) \ {0} = BC(D)`, for every family and isocrystal. -/
theorem puncturedBC_bot {k : Type} [Field k] [CharP k p] [PerfectRing k p] {C : Type*}
    [Category C] (Y : YRingFamily p k C) (D : Type) [AddCommGroup D] [Isocrystal p k D]
    [FiniteDimensional K(p, k) D] : Y.puncturedBC D ⊥ = Y.absoluteBC D :=
  Subfunctor.ext (funext fun _ => Set.ext fun _ =>
    ⟨fun h => h.1, fun h => ⟨h, fun _ _ hT => hT.elim⟩⟩)

/-- Degenerate (decided): with no geometric points (`P = ⊥`) every class of `BC(D[1])` is
nowhere-vanishing: `BC(D[1]) \ {0} = BC(D[1])`, for every family and isocrystal. -/
theorem puncturedBCOne_bot {k : Type} [Field k] [CharP k p] [PerfectRing k p] {C : Type*}
    [Category C] (Y : YRingFamily p k C) (D : Type) [AddCommGroup D] [Isocrystal p k D]
    [FiniteDimensional K(p, k) D] : Y.puncturedBCOne D ⊥ = ⊤ :=
  Subfunctor.ext (funext fun _ => Set.ext fun _ =>
    ⟨fun _ => trivial, fun _ _ _ hT => hT.elim⟩)

/-- `(X) ∈ Div¹(pt)`: the divisor of the section `X` of `O(1)` (topology `⊥`). -/
theorem span_X_mem_cartierDivisorOfDegree_one :
    Ideal.span {(Polynomial.X : Polynomial K(p, ZMod p))} ∈
      ((polyFamily p).cartierDivisorOfDegree ⊥ ⊤ 1).obj pt := by
  rw [YRingFamily.cartierDivisorOfDegree, sheafify_bot]
  exact ⟨_, X_mem_puncturedBC p, congrArg (Ideal.span {·}) (one_smul K(p, ZMod p) _).symm⟩

/-- Non-instance: the zero ideal is no Cartier divisor: `(0) ∉ Div^d(pt)` (topology `⊥`). -/
theorem bot_not_mem_cartierDivisorOfDegree (d : ℕ) :
    (⊥ : Ideal (Polynomial K(p, ZMod p))) ∉
      ((polyFamily p).cartierDivisorOfDegree ⊥ ⊤ d).obj pt := by
  rw [YRingFamily.cartierDivisorOfDegree, sheafify_bot]
  rintro ⟨x, hx, h⟩
  refine hx.2 (𝟙 _) trivial ?_
  rw [op_id, CategoryTheory.Functor.map_id]
  refine (LinearEquiv.map_eq_zero_iff (coord p _ (-(d : ℤ)))).1 ?_
  exact Ideal.span_singleton_eq_bot.1 h.symm

/-- Degenerate (decided): for the topology `⊤` the empty sieve covers `pt` (it is the empty
space), so every ideal, `(0)` included, is `⊤`-locally a divisor: `(0) ∈ Div^d(pt)`. -/
theorem bot_mem_cartierDivisorOfDegree_top (d : ℕ) :
    (⊥ : Ideal (Polynomial K(p, ZMod p))) ∈
      ((polyFamily p).cartierDivisorOfDegree ⊤ ⊤ d).obj pt :=
  GrothendieckTopology.top_covering

/-- Degenerate (decided): the empty divisor `(1) = O ∈ Div(pt)`, in degree `0` (topology `⊥`). -/
theorem top_mem_cartierDivisors : (⊤ : Ideal (Polynomial K(p, ZMod p))) ∈
    ((polyFamily p).cartierDivisors ⊥ ⊤).obj pt := by
  rw [YRingFamily.cartierDivisors, sheafify_bot, Subfunctor.iSup_obj]
  refine Set.mem_iUnion.2 ⟨0, ?_⟩
  refine ⟨1 ⊗ₜ e1 p 0, ⟨one_mem_absoluteBC p, fun T g _ => ?_⟩, ?_⟩
  · obtain ⟨⟨⟩⟩ := T
    rw [Subsingleton.elim g (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    intro h
    have h1 := congrArg (coord p _ 0) h
    rw [map_zero] at h1
    change (1 : K(p, ZMod p)) • (1 : Polynomial K(p, ZMod p)) = 0 at h1
    simp at h1
  · exact (Ideal.span_singleton_one.symm.trans
      (congrArg (Ideal.span {·}) (one_smul K(p, ZMod p) _).symm))

/-- Degenerate: `F^∅` is a point (the empty tuple), for every presheaf `F`. -/
theorem subsingleton_piPower_empty {C : Type} [Category C] (F : Cᵒᵖ ⥤ Type) (S : Cᵒᵖ) :
    Subsingleton ((F.piPower PEmpty).obj S) :=
  inferInstanceAs (Subsingleton (PEmpty → F.obj S))

/-- Agreement: `F^{Fin d}` is the `d`-th power `tuplePower F d` of `BeilinsonDrinfeld.Divisor`. -/
theorem piPower_fin_eq_tuplePower {C : Type} [Category C] (F : Cᵒᵖ ⥤ Type) (d : ℕ) :
    F.piPower (Fin d) = F.tuplePower d :=
  rfl

end FarguesFontaineBanachColmezSanity
