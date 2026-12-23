import Canon.AlgebraicTopology.Spectrum.Global.EilenbergMacLane.Sanity

/-!
# Monoid-like elements of a global power functor

The power operations of a monoid ring `R[M]` with `P^m(r · a) = P^m(r) · a^m` make the elements of
`M` monoid-like, and the maps of global power functors `R[M] → S` are the pairs of a map `R → S` and
a monoid homomorphism from `M` to the monoid-like elements of `S`. In a constant global power
functor all elements are monoid-like; in the representation rings the element `2` is not.
-/

section

universe u

open CategoryTheory
open scoped Wreath

namespace GlobalGreenFunctor

variable {R S : GlobalGreenFunctor.{u}} {G K : Type} [Group G] [Finite G] [Group K] [Finite K]

/-- A morphism of global Green functors commutes with transfers along injective homomorphisms. -/
theorem Hom.app_trAlong (φ : Hom R S) (α : K →* G) (hα : Function.Injective α) (x : R.obj K) :
    φ.app G (R.trAlong α hα x) = S.trAlong α hα (φ.app K x) := by
  change φ.app G (R.tr _ (R.res _ x)) = S.tr _ (S.res _ (φ.app K x))
  rw [φ.app_tr, φ.app_res]

/-- A morphism of global Green functors commutes with external products. -/
theorem Hom.app_extProd (φ : Hom R S) (x : R.obj G) (y : R.obj K) :
    φ.app (G × K) (R.extProd x y) = S.extProd (φ.app G x) (φ.app K y) := by
  rw [extProd, map_mul, φ.app_res, φ.app_res]
  rfl

/-- A morphism of global Green functors commutes with the sum of sequences `(x ⊕ y)_m`. -/
theorem Hom.app_expAdd (φ : Hom R S) (x y : ∀ m : ℕ, R.obj (≀[m] G)) (m : ℕ) :
    φ.app _ (R.expAdd x y m) =
      S.expAdd (fun k => φ.app _ (x k)) (fun k => φ.app _ (y k)) m := by
  rw [expAdd, map_sum]
  exact Finset.sum_congr rfl fun k _ =>
    (φ.app_trAlong _ _ _).trans (congrArg _ (φ.app_extProd _ _))

namespace PowerOperations

variable (P : R.PowerOperations)

/-- The group `Σ_m` acts on `x^m`: restricted to the trivial group, `P^m(x)` is `x^m`. -/
theorem res_one_pow (m : ℕ) (x : R.obj Unit) :
    R.res (1 : Unit →* ≀[m] Unit) (P.pow m x) = x ^ m := by
  have hu : ∀ {N : Type} [Group N] (f g : Unit →* N), f = g := fun f g =>
    MonoidHom.ext fun _ => (map_one f).trans (map_one g).symm
  have h1 : R.res (1 : Unit →* ≀[1] Unit) (P.pow 1 x) = x := by
    rw [hu 1 (Equiv.Perm.wreathUnit Unit), P.res_pow_one]
  induction m with
  | zero => rw [P.pow_zero, map_one, _root_.pow_zero]
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact h1.trans (pow_one x).symm
    · calc R.res 1 (P.pow (m + 1) x)
          = R.res ((Equiv.Perm.wreathSum rfl Unit).comp 1) (P.pow (m + 1) x) := by rw [hu 1 _]
        _ = R.res (1 : Unit →* (≀[m] Unit) × (≀[1] Unit)) (R.extProd (P.pow m x) (P.pow 1 x)) := by
          rw [R.res_comp, P.res_pow_add m 1 hm Nat.one_pos]
        _ = R.res ((MonoidHom.fst (≀[m] Unit) (≀[1] Unit)).comp 1) (P.pow m x) *
            R.res ((MonoidHom.snd (≀[m] Unit) (≀[1] Unit)).comp 1) (P.pow 1 x) := by
          rw [extProd, map_mul, R.res_comp, R.res_comp]
        _ = x ^ (m + 1) := by
          rw [hu ((MonoidHom.fst _ _).comp _) 1, hu ((MonoidHom.snd _ _).comp _) 1, ih, h1,
            pow_succ]

/-- The formula `P^m(x) = p_{Σ_m}^*(x)`, without the exponent, holds for all `m ≥ 1` only at the
monoid-like elements with `x² = x`. -/
theorem forall_pow_eq_res_iff (x : R.obj Unit) :
    (∀ m : ℕ, 0 < m → P.pow m x = R.res (1 : ≀[m] Unit →* Unit) x) ↔
      x ∈ P.monoidLike ∧ x * x = x := by
  have hx : x * x = x → ∀ m : ℕ, 0 < m → x ^ m = x := fun h m hm => by
    induction m, hm using Nat.le_induction with
    | base => exact pow_one x
    | succ m _ ih => rw [pow_succ, ih, h]
  refine ⟨fun h => ?_, fun ⟨h, h2⟩ m hm => by rw [h m hm, hx h2 m hm]⟩
  have h2 : x * x = x := by
    rw [← pow_two, ← P.res_one_pow 2 x, h 2 Nat.two_pos, ← R.res_comp]
    exact R.res_id x
  exact ⟨fun m hm => by rw [h m hm, hx h2 m hm], h2⟩

end PowerOperations

/-- Power operations restrict to a global Green subfunctor that they preserve. -/
def PowerOperations.restrict (P : S.PowerOperations) (φ : Hom R S)
    (hφ : ∀ (G : Type) [Group G] [Finite G], Function.Injective (φ.app G))
    (pow : ∀ {G : Type} [Group G] [Finite G] (m : ℕ), R.obj G → R.obj (≀[m] G))
    (h : ∀ {G : Type} [Group G] [Finite G] (m : ℕ) (x : R.obj G),
      φ.app _ (pow m x) = P.pow m (φ.app G x)) : R.PowerOperations where
  pow := pow
  pow_zero x := hφ _ (by rw [h, P.pow_zero, map_one])
  pow_one_eq m := hφ _ (by rw [h, map_one, P.pow_one_eq, map_one])
  res_pow_one x := hφ _ (by rw [φ.app_res, h, P.res_pow_one])
  pow_res α m x := hφ _ (by rw [h, φ.app_res, φ.app_res, h, P.pow_res])
  pow_mul m x y := hφ _ (by rw [h, map_mul, map_mul, h, h, P.pow_mul])
  res_pow_add k l hk hl x := hφ _ (by
    rw [φ.app_res, h, P.res_pow_add k l hk hl, φ.app_extProd, h, h])
  res_pow_mul k m hk hm x := hφ _ (by rw [φ.app_res, h, P.res_pow_mul k m hk hm, h, h])
  pow_add m x y := hφ _ (by
    rw [h, map_add, P.pow_add, φ.app_expAdd]
    simp only [h])
  pow_tr H m x := hφ _ <| (h _ _).trans <| (congrArg _ (φ.app_tr H x)).trans <|
    (P.pow_tr H m _).trans <| (congrArg _ (h m x).symm).trans (φ.app_trAlong _ _ _).symm

section Constant

/-- The index of `H` is the sum, over the double cosets `K gᵢ H`, of the indices of `K ∩ gᵢ H gᵢ⁻¹`
in `K`. -/
theorem index_eq_sum_index {G : Type} [Group G] [Finite G] (K H : Subgroup G) (n : ℕ)
    (g : Fin n → G) (hg : ∀ γ : G, ∃! i, ∃ k ∈ K, ∃ h ∈ H, k * g i * h = γ) :
    H.index = ∑ i, ((H.map (MulAut.conj (g i)).toMonoidHom).subgroupOf K).index := by
  have hS (i : Fin n) (k : K) : k ∈ (H.map (MulAut.conj (g i)).toMonoidHom).subgroupOf K ↔
      (g i)⁻¹ * k * g i ∈ H := by
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_map]
    refine ⟨?_, fun h => ⟨_, h, by simp [mul_assoc]⟩⟩
    rintro ⟨h, hh, e⟩
    rw [← e]
    simpa [mul_assoc] using hh
  let f (p : Σ i, K ⧸ (H.map (MulAut.conj (g i)).toMonoidHom).subgroupOf K) : G ⧸ H :=
    Quotient.liftOn' p.2 (fun k => (QuotientGroup.mk ((k : G) * g p.1) : G ⧸ H)) fun a b hab => by
      rw [QuotientGroup.leftRel_apply, hS] at hab
      refine QuotientGroup.eq.2 ?_
      simpa [mul_assoc] using hab
  have hf : Function.Bijective f := by
    refine ⟨?_, fun x => ?_⟩
    · rintro ⟨i, a⟩ ⟨j, b⟩ hab
      induction a using Quotient.inductionOn' with | _ a => ?_
      induction b using Quotient.inductionOn' with | _ b => ?_
      have hab' : ((a : G) * g i)⁻¹ * (b * g j) ∈ H := QuotientGroup.eq.1 hab
      obtain rfl : i = j := (hg (b * g j)).unique
        ⟨a, a.2, _, hab', mul_inv_cancel_left _ _⟩ ⟨b, b.2, 1, one_mem _, mul_one _⟩
      refine congrArg (Sigma.mk i) (Quotient.sound' ?_)
      rw [QuotientGroup.leftRel_apply, hS]
      simpa [mul_assoc] using hab'
    · induction x using Quotient.inductionOn' with | _ x => ?_
      obtain ⟨i, ⟨k, hk, h, hh, e⟩, -⟩ := hg x
      refine ⟨⟨i, QuotientGroup.mk ⟨k, hk⟩⟩, QuotientGroup.eq.2 ?_⟩
      rw [← e]
      simpa [mul_assoc] using hh
  rw [Subgroup.index, ← Nat.card_eq_of_bijective f hf, Nat.card_sigma]
  rfl

theorem card_wreath (m : ℕ) (G : Type) [Group G] :
    Nat.card (≀[m] G) = Nat.card G ^ m * m.factorial := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card (α := Equiv.Perm _), Fintype.card_perm, Fintype.card_fin]

/-- The constant global Green functor: every value is `A`, restrictions are identities, and
transfers multiply by the index. -/
noncomputable def constant (A : Type u) [CommRing A] : GlobalGreenFunctor.{u} where
  obj _ _ _ := A
  res _ := RingHom.id A
  res_id _ := rfl
  res_comp _ _ _ := rfl
  res_conj _ _ := rfl
  tr H := AddMonoidHom.mulLeft (H.index : A)
  tr_top x := by simp
  tr_tr H L x := by
    simp [Subgroup.index_map_subtype, mul_comm, mul_left_comm]
  res_tr_of_surjective α hα H x := by
    simp [Subgroup.index_comap_of_surjective _ hα]
  res_tr K H n g hg x := by
    simp only [RingHom.id_apply, AddMonoidHom.coe_mulLeft]
    rw [index_eq_sum_index K H n g hg, Nat.cast_sum, Finset.sum_mul]
  tr_mul_res H x y := by simp [mul_assoc]

/-- The transfer along an injective homomorphism `K → G` multiplies by `|G| / |K|`. -/
theorem constant_trAlong {A : Type u} [CommRing A] {K G : Type} [Group K] [Group G] [Finite K]
    [Finite G] (α : K →* G) (hα : Function.Injective α) {c : ℕ} (h : Nat.card G = c * Nat.card K)
    (x : A) : (constant A).trAlong α hα x = (c * x : A) := by
  have e : α.range.index * Nat.card K = Nat.card G := by
    rw [← Subgroup.index_mul_card α.range, Nat.card_congr (MonoidHom.ofInjective hα).toEquiv]
  rw [← Nat.eq_of_mul_eq_mul_right Nat.card_pos (e.trans h)]
  rfl

/-- The power operations `P^m(x) = x^m` of a constant global functor. -/
noncomputable def constantPower (A : Type u) [CommRing A] : (constant A).PowerOperations where
  pow m x := (x ^ m : A)
  pow_zero x := _root_.pow_zero (M := A) x
  pow_one_eq m := one_pow (M := A) m
  res_pow_one x := pow_one (M := A) x
  pow_res _ _ _ := rfl
  pow_mul m x y := mul_pow (M := A) x y m
  res_pow_add k l _ _ x := pow_add (M := A) x k l
  res_pow_mul k m _ _ x := pow_mul' (M := A) x k m
  pow_add {G} _ _ m x y := by
    refine (add_pow (R := A) x y m).trans ((Finset.sum_range _).trans ?_)
    refine Finset.sum_congr rfl fun k _ => (mul_comm _ _).trans (constant_trAlong _ _ ?_ _).symm
    have hk : (k : ℕ) ≤ m := Nat.lt_succ_iff.1 k.2
    have hp : Nat.card G ^ m = Nat.card G ^ (k : ℕ) * Nat.card G ^ (m - k) := by
      rw [← _root_.pow_add, Nat.add_sub_of_le hk]
    rw [Nat.card_prod, card_wreath, card_wreath, card_wreath, hp,
      ← Nat.choose_mul_factorial_mul_factorial hk]
    ring
  pow_tr {G} _ _ H m x := by
    refine (mul_pow (M := A) _ _ _).trans ?_
    rw [← Nat.cast_pow]
    refine (constant_trAlong _ _ ?_ _).symm
    rw [card_wreath, card_wreath, ← H.index_mul_card, mul_pow, mul_assoc]

/-- In a constant global power functor every element is monoid-like. -/
theorem constantPower_monoidLike (A : Type u) [CommRing A] :
    (constantPower A).monoidLike = ⊤ :=
  eq_top_iff.2 fun _ _ _ _ => rfl

/-- The monoid ring `R[M]` of a constant global power functor `R` has power operations with
`P^m(r · a) = P^m(r) · a^m`. -/
theorem exists_powerOperations_monoidRing (A : Type u) [CommRing A] (M : Type u) [CommMonoid M] :
    ∃ Q : ((constant A).monoidRing M).PowerOperations,
      ∀ {G : Type} [Group G] [Finite G] (m : ℕ) (a : M) (r : (constant A).obj G),
        Q.pow m (MonoidAlgebra.single a r) =
          MonoidAlgebra.single (a ^ m) ((constantPower A).pow m r) := by
  let φ : Hom ((constant A).monoidRing M) (constant (MonoidAlgebra A M)) :=
    { app := fun _ _ _ => RingHom.id (MonoidAlgebra A M)
      app_res := fun _ (x : MonoidAlgebra A M) => MonoidAlgebra.ext <| Finsupp.ext fun a =>
        MonoidAlgebra.coeff_mapRingHom (RingHom.id A) x a
      app_tr := fun {G} _ _ H (x : MonoidAlgebra A M) => MonoidAlgebra.ext <| Finsupp.ext fun a =>
        show (H.index : A) * (x.coeff a : A) = ((H.index : MonoidAlgebra A M) * x).coeff a by
          rw [← nsmul_eq_mul, ← nsmul_eq_mul]
          rfl }
  exact ⟨(constantPower (MonoidAlgebra A M)).restrict φ (fun _ _ _ => Function.injective_id)
    (fun m x => (x ^ m : MonoidAlgebra A M)) fun _ _ => rfl, fun _ _ _ =>
      MonoidAlgebra.single_pow ..⟩

end Constant

section MonoidRing

variable {M : Type u} [CommMonoid M]

/-- The ring homomorphism `R(G)[M] → S(G)`, `r · a ↦ φ(r) · p_G^*(ψ(a))`, given by a morphism
`φ : R → S` of global Green functors and a monoid homomorphism `ψ : M → S(e)`. -/
noncomputable def monoidRingLift (φ : Hom R S) (ψ : M →* S.obj Unit) (G : Type) [Group G]
    [Finite G] : MonoidAlgebra (R.obj G) M →+* S.obj G :=
  MonoidAlgebra.liftNCRingHom (φ.app G) ((S.res (1 : G →* Unit) : S.obj Unit →* S.obj G).comp ψ)
    fun _ _ => Commute.all _ _

theorem monoidRingLift_single (φ : Hom R S) (ψ : M →* S.obj Unit) (a : M) (r : R.obj G) :
    monoidRingLift φ ψ G (MonoidAlgebra.single a r) = φ.app G r * S.res 1 (ψ a) :=
  MonoidAlgebra.liftNCRingHom_single _ _ _ _ _

/-- The ring homomorphisms `monoidRingLift` form a morphism `R[M] → S` of global Green functors. -/
noncomputable def monoidRingHom (φ : Hom R S) (ψ : M →* S.obj Unit) : Hom (R.monoidRing M) S where
  app G _ _ := monoidRingLift φ ψ G
  app_res {G K} _ _ _ _ α x := by
    have h : (monoidRingLift φ ψ K).comp (MonoidAlgebra.mapRingHom M (R.res α)) =
        (S.res α).comp (monoidRingLift φ ψ G) := by
      refine MonoidAlgebra.ringHom_ext (fun r => ?_) fun a => ?_ <;>
        rw [RingHom.comp_apply, RingHom.comp_apply, MonoidAlgebra.mapRingHom_single,
          monoidRingLift_single, monoidRingLift_single, map_mul, ← S.res_comp, φ.app_res] <;> rfl
    exact RingHom.congr_fun h x
  app_tr {G} _ _ H x := by
    have h : (monoidRingLift φ ψ G : MonoidAlgebra (R.obj G) M →+ S.obj G).comp
        (AddMonoidHom.mk' (MonoidAlgebra.map (R.tr H)) (MonoidAlgebra.map_add _)) =
        (S.tr H).comp (monoidRingLift φ ψ H : MonoidAlgebra (R.obj H) M →+ S.obj H) := by
      refine MonoidAlgebra.addMonoidHom_ext fun a r => ?_
      change monoidRingLift φ ψ G (MonoidAlgebra.map (R.tr H) (MonoidAlgebra.single a r)) =
        S.tr H (monoidRingLift φ ψ H (MonoidAlgebra.single a r))
      rw [MonoidAlgebra.map_single, monoidRingLift_single, monoidRingLift_single, φ.app_tr,
        ← S.tr_mul_res, ← S.res_comp]
      rfl
    exact DFunLike.congr_fun h x

end MonoidRing

end GlobalGreenFunctor

namespace GlobalPowerFunctor

open GlobalGreenFunctor

/-- Morphisms of global power functors take monoid-like elements to monoid-like elements. -/
theorem Hom.app_mem_monoidLike {R S : GlobalPowerFunctor.{u}} (f : Hom R S)
    {x : R.toGlobalGreenFunctor.obj Unit} (hx : x ∈ R.P.monoidLike) :
    f.app Unit x ∈ S.P.monoidLike := fun m hm => by
  rw [← f.app_pow, hx m hm, f.app_res, map_pow]

/-- In the representation rings `RU`, where `P²` of the class of `ℂ²` is not fixed by the swap, the
element `2` is not monoid-like. -/
theorem two_notMem_monoidLike (R : GlobalPowerFunctor.{0}) (hR : R.IsUnitaryRepresentationRing) :
    (2 : R.toGlobalGreenFunctor.obj Unit) ∉ R.P.monoidLike := fun h => by
  have h2 := EilenbergMacLaneSanity.isUnitaryRepresentationRing_χ_pow_two_swap R hR 2
    (map_ofNat (hR.χ Unit) 2)
  rw [h 2 Nat.two_pos, hR.χ_res, map_pow, map_ofNat] at h2
  norm_num at h2

variable {M : Type u} [CommMonoid M] {R : GlobalPowerFunctor.{u}}
  {Q : (R.toGlobalGreenFunctor.monoidRing M).PowerOperations}
  (hQ : ∀ {G : Type} [Group G] [Finite G] (m : ℕ) (a : M) (r : R.toGlobalGreenFunctor.obj G),
    Q.pow m (MonoidAlgebra.single a r) = MonoidAlgebra.single (a ^ m) (R.P.pow m r))

include hQ

/-- The elements of `M` are monoid-like in `R[M]`, whose power operations are
`P^m(r · a) = P^m(r) · a^m`. -/
theorem single_mem_monoidLike (a : M) :
    (MonoidAlgebra.single a 1 : MonoidAlgebra (R.toGlobalGreenFunctor.obj Unit) M) ∈
      Q.monoidLike := fun m _ => by
  rw [hQ, R.P.pow_one_eq]
  change _ = MonoidAlgebra.mapRingHom M (R.toGlobalGreenFunctor.res 1)
    ((MonoidAlgebra.single a 1 : MonoidAlgebra (R.toGlobalGreenFunctor.obj Unit) M) ^ m)
  rw [MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.mapRingHom_single, map_one]

/-- The property that `Mon(S)` is made for: the maps of global power functors `R[M] → S` are the
pairs of a map `φ : R → S` and a monoid homomorphism `ψ : M → Mon(S)`. -/
theorem existsUnique_monoidRing_hom {S : GlobalPowerFunctor.{u}} (φ : Hom R S)
    (ψ : M →* S.P.monoidLike) :
    ∃! f : Hom ⟨R.toGlobalGreenFunctor.monoidRing M, Q⟩ S,
      (∀ (G : Type) [Group G] [Finite G] (r : R.toGlobalGreenFunctor.obj G),
        f.app G (MonoidAlgebra.single 1 r) = φ.app G r) ∧
      ∀ a : M, f.app Unit (MonoidAlgebra.single a 1) = ψ a := by
  let f := monoidRingHom φ.toHom (S.P.monoidLike.subtype.comp ψ)
  have single (G : Type) [Group G] [Finite G] (m : ℕ) (a : M) (r : R.toGlobalGreenFunctor.obj G) :
      f.app _ (Q.pow m (MonoidAlgebra.single a r)) =
        S.P.pow m (f.app G (MonoidAlgebra.single a r)) := by
    rw [hQ]
    change monoidRingLift _ _ _ _ = S.P.pow m (monoidRingLift _ _ _ _)
    rw [monoidRingLift_single, monoidRingLift_single, S.P.pow_mul, φ.app_pow, S.P.pow_res]
    congr 1
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [S.P.pow_zero, map_one, _root_.pow_zero, map_one, map_one]
    · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Submonoid.subtype_apply,
        Submonoid.subtype_apply, (ψ a).2 m hm, ← S.toGlobalGreenFunctor.res_comp, map_pow]
      rfl
  refine ⟨⟨f, fun {G} _ _ m x => ?_⟩, ⟨fun G _ _ r => ?_, fun a => ?_⟩, fun f' hf' => ?_⟩
  · revert m
    refine MonoidAlgebra.induction_linear (motive := fun x => ∀ m, f.app _ (Q.pow m x) =
      S.P.pow m (f.app G x)) x (fun m => ?_) (fun x y hx hy m => ?_) fun a r m => single G m a r
    · have h := single G m 1 0
      rwa [MonoidAlgebra.single_zero] at h
    · refine (congrArg (f.app _) (Q.pow_add m x y)).trans ((f.app_expAdd _ _ m).trans ?_)
      refine Eq.trans ?_ (congrArg (S.P.pow m) (map_add (f.app G) x y)).symm
      rw [S.P.pow_add, funext hx, funext hy]
      rfl
  · refine (monoidRingLift_single _ _ _ _).trans ?_
    rw [map_one, map_one, mul_one]
  · refine (monoidRingLift_single _ _ _ _).trans ?_
    rw [map_one, one_mul]
    exact S.toGlobalGreenFunctor.res_id _
  · have h (G : Type) [Group G] [Finite G] : f'.app G = f.app G := by
      refine MonoidAlgebra.ringHom_ext (fun r => ?_) fun a => ?_
      · refine (hf'.1 G r).trans (Eq.trans ?_ (monoidRingLift_single _ _ _ _).symm)
        rw [map_one, map_one, mul_one]
      · have e := f'.app_res (1 : G →* Unit)
          (MonoidAlgebra.single a 1 : MonoidAlgebra (R.toGlobalGreenFunctor.obj Unit) M)
        rw [hf'.2] at e
        refine Eq.trans (congrArg (f'.app G) ?_) (e.trans
          (Eq.trans ?_ (monoidRingLift_single _ _ _ _).symm))
        · exact ((MonoidAlgebra.mapRingHom_single _ _ _).trans (by rw [map_one])).symm
        · rw [map_one, one_mul]
          rfl
    obtain ⟨⟨f', _, _⟩, _⟩ := f'
    obtain rfl : f' = f.app := funext fun G => funext fun _ => funext fun _ => h G
    rfl

end GlobalPowerFunctor

end
