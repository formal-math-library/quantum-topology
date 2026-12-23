import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Adic
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Free

universe u

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}}

/-- An `E∞` map commutes with the product of `π₀`. -/
private theorem pi0Mul_mk_map {A B : EInfinityRingSpace P} (g : Hom A B) (a b : A.carrier) :
    B.pi0Mul (.mk (g.toContinuousMap a)) (.mk (g.toContinuousMap b)) =
      ZerothHomotopy.lift (ZerothHomotopy.mk ∘ g.toContinuousMap)
        (fun _ _ p => ZerothHomotopy.sound (p.map g.toContinuousMap.continuous))
        (A.pi0Mul (.mk a) (.mk b)) := by
  change ZerothHomotopy.mk (B.mulAct.act _ ![g.toContinuousMap a, g.toContinuousMap b]) =
    ZerothHomotopy.mk (g.toContinuousMap (A.mulAct.act _ ![a, b]))
  have h : (g.toContinuousMap ∘ ![a, b]) = ![g.toContinuousMap a, g.toContinuousMap b] := by
    funext i; fin_cases i <;> rfl
  rw [g.isHom_mul, h]

/-- An `E∞` map carries the unit `1` to `1`. -/
private theorem map_one {A B : EInfinityRingSpace P} (g : Hom A B) :
    g.toContinuousMap A.one = B.one := by
  change g.toContinuousMap (A.mulAct.act default Fin.elim0) = B.mulAct.act default Fin.elim0
  rw [g.isHom_mul]
  exact congrArg (B.mulAct.act default) (Subsingleton.elim _ _)

/-- An `E∞` map carries the zero `0` to `0`. -/
private theorem hom_map_zero {A B : EInfinityRingSpace P} (g : Hom A B) :
    g.toContinuousMap A.zero = B.zero := by
  change g.toContinuousMap (A.addAct.act default Fin.elim0) = B.addAct.act default Fin.elim0
  rw [g.isHom_add]
  exact congrArg (B.addAct.act default) (Subsingleton.elim _ _)

private theorem comp_vec2 {X Y : Type*} (g : X → Y) (x y : X) : g ∘ ![x, y] = ![g x, g y] := by
  funext i; fin_cases i <;> rfl

private theorem mk_eq_iff {X : Type*} [TopologicalSpace X] {x y : X} :
    ZerothHomotopy.mk x = ZerothHomotopy.mk y ↔ Joined x y :=
  ⟨fun h => Quotient.exact h, fun h => ZerothHomotopy.sound h.somePath⟩

/-- The binary operations chosen by `pi0Add` and `pi0Mul` are the same for every `A`. -/
private theorem exists_pi0Add_mk : ∃ c : P.add.ops 2, ∀ (A : EInfinityRingSpace P) (x y),
    A.pi0Add (.mk x) (.mk y) = .mk (A.addAct.act c ![x, y]) :=
  ⟨_, fun _ _ _ => rfl⟩

private theorem exists_pi0Mul_mk : ∃ c : P.mul.ops 2, ∀ (A : EInfinityRingSpace P) (x y),
    A.pi0Mul (.mk x) (.mk y) = .mk (A.mulAct.act c ![x, y]) :=
  ⟨_, fun _ _ _ => rfl⟩

/-- A subset closed under `Joined` (a union of path components): points joined in the space are
joined in the subset. -/
private theorem joined_subtype_of_joined {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : ∀ x y, Joined x y → x ∈ S → y ∈ S) {x y : S} (h : Joined x.1 y.1) : Joined x y :=
  ((isPathConnected_pathComponent.joinedIn x.1 (mem_pathComponent_self x.1) y.1 h).mono
    fun _ hz => hS _ _ hz x.2).joined_subtype

private theorem eq_of_joined_ofCommRing {R : Type u} [CommRing R]
    {x y : (ofCommRing P R).carrier} (h : Joined x y) : x = y := by
  have : DiscreteTopology (ofCommRing P R).carrier := ⟨rfl⟩
  have := PreconnectedSpace.constant (α := unitInterval) inferInstance
    h.somePath.continuous (x := 0) (y := 1)
  exact (h.somePath.source.symm.trans this).trans h.somePath.target

private theorem ofCommRing_add_act {R : Type u} [CommRing R] {n : ℕ} (c : P.add.ops n)
    (v : Fin n → R) : @Eq R ((ofCommRing P R).addAct.act c v) (∑ i, v i) := rfl

private theorem ofCommRing_mul_act {R : Type u} [CommRing R] {n : ℕ} (c : P.mul.ops n)
    (v : Fin n → R) : @Eq R ((ofCommRing P R).mulAct.act c v) (∏ i, v i) := rfl

private theorem ofCommRing_zero {R : Type u} [CommRing R] : @Eq R (ofCommRing P R).zero 0 :=
  (ofCommRing_add_act default Fin.elim0).trans (Fin.sum_univ_zero _)

private theorem ofCommRing_one {R : Type u} [CommRing R] : @Eq R (ofCommRing P R).one 1 :=
  (ofCommRing_mul_act default Fin.elim0).trans (Fin.prod_univ_zero _)

/-- `π₀` of a discrete ring `R` is `R`, so `ofCommRing P R` is a grouplike test object. -/
private noncomputable def pi0RingOfCommRing (R : Type u) [CommRing R] :
    (ofCommRing P R).Pi0Ring where
  ring := CommRingCat.of R
  equiv := Equiv.ofBijective (fun r : R => ZerothHomotopy.mk (X := (ofCommRing P R).carrier) r)
    ⟨fun _ _ h => eq_of_joined_ofCommRing (P := P) (R := R)
      (mk_eq_iff (X := (ofCommRing P R).carrier) |>.1 h),
      ZerothHomotopy.mk_surjective (X := (ofCommRing P R).carrier)⟩
  map_add x y := by
    obtain ⟨c, hc⟩ := exists_pi0Add_mk (P := P)
    refine (hc (ofCommRing P R) x y).trans ?_ |>.symm
    refine congrArg (ZerothHomotopy.mk (X := (ofCommRing P R).carrier)) ?_
    exact (ofCommRing_add_act c ![x, y]).trans (by rw [Fin.sum_univ_two]; rfl)
  map_mul x y := by
    obtain ⟨c, hc⟩ := exists_pi0Mul_mk (P := P)
    refine (hc (ofCommRing P R) x y).trans ?_ |>.symm
    refine congrArg (ZerothHomotopy.mk (X := (ofCommRing P R).carrier)) ?_
    exact (ofCommRing_mul_act c ![x, y]).trans (by rw [Fin.prod_univ_two]; rfl)

/-- Every `E∞` map `ℤ → ℤ` of discrete rings is the identity. -/
private theorem hom_int_apply (f : Hom (ofCommRing P (ULift.{u} ℤ)) (ofCommRing P (ULift.{u} ℤ)))
    (n : ℤ) : ULift.down (f.toContinuousMap (ULift.up.{u} n : ULift.{u} ℤ)) = n := by
  obtain ⟨c, -⟩ := exists_pi0Add_mk (P := P)
  let φ : ℤ → ℤ := fun a => ULift.down (f.toContinuousMap (ULift.up.{u} a : ULift.{u} ℤ))
  have hadd : ∀ a b : ℤ, φ (a + b) = φ a + φ b := by
    intro a b
    have h := f.isHom_add c ![(ULift.up.{u} a : ULift.{u} ℤ), ULift.up.{u} b]
    have e1 : @Eq (ULift.{u} ℤ)
        ((ofCommRing P (ULift.{u} ℤ)).addAct.act c ![(ULift.up.{u} a : ULift.{u} ℤ), ULift.up b])
        (ULift.up.{u} (a + b)) :=
      (ofCommRing_add_act (R := ULift.{u} ℤ) c _).trans ((Fin.sum_univ_two _).trans rfl)
    have e2 : @Eq (ULift.{u} ℤ)
        ((ofCommRing P (ULift.{u} ℤ)).addAct.act c
          (⇑f.toContinuousMap ∘ ![(ULift.up.{u} a : ULift.{u} ℤ), ULift.up.{u} b]))
        ((show ULift.{u} ℤ from f.toContinuousMap (ULift.up.{u} a : ULift.{u} ℤ)) +
          (show ULift.{u} ℤ from f.toContinuousMap (ULift.up.{u} b : ULift.{u} ℤ))) :=
      (ofCommRing_add_act (R := ULift.{u} ℤ) c _).trans ((Fin.sum_univ_two _).trans rfl)
    exact congrArg ULift.down ((congrArg f.toContinuousMap e1).symm.trans (h.trans e2))
  have h0 : φ 0 = 0 := congrArg ULift.down
    ((congrArg f.toContinuousMap (ofCommRing_zero (R := ULift.{u} ℤ)).symm).trans
      ((hom_map_zero f).trans (ofCommRing_zero (R := ULift.{u} ℤ))))
  have h1 : φ 1 = 1 := congrArg ULift.down
    ((congrArg f.toContinuousMap (ofCommRing_one (R := ULift.{u} ℤ)).symm).trans
      ((map_one f).trans (ofCommRing_one (R := ULift.{u} ℤ))))
  let g : ℤ →+ ℤ := { toFun := φ, map_zero' := h0, map_add' := hadd }
  have hg : g = AddMonoidHom.id ℤ := AddMonoidHom.ext_int h1
  exact DFunLike.congr_fun hg n

namespace FreeOnOneGenerator

variable (F : FreeOnOneGenerator P)

/-- Evaluation at `t` is onto `π₀`: every point `b` of a grouplike `E∞`-ring `B` is joined by a
path to `f(t)` for some `E∞` map `f : S{t} → B`.
Catalogue: ht-not-free-e-ring-on-a-generator. -/
theorem exists_hom_joined_gen (B : EInfinityRingSpace P) (hB : Nonempty B.Pi0Ring)
    (b : B.carrier) : ∃ f : Hom F.obj B, Joined (f.toContinuousMap F.gen) b := by
  obtain ⟨x, hx⟩ := (F.isWeakHomotopyEquiv_eval B hB).1.2 (ZerothHomotopy.mk b)
  obtain ⟨f, rfl⟩ := ZerothHomotopy.mk_surjective x
  exact ⟨f, Quotient.exact hx⟩

/-- Evaluation at `t` is injective on `π₀`: two `E∞` maps `S{t} → B` whose values at `t` are
joined by a path are joined by a path in the mapping space `Map_CAlg(S{t}, B)`.
Catalogue: ht-not-free-e-ring-on-a-generator. -/
theorem joined_of_joined_gen (B : EInfinityRingSpace P) (hB : Nonempty B.Pi0Ring)
    (f f' : Hom F.obj B) (h : Joined (f.toContinuousMap F.gen) (f'.toContinuousMap F.gen)) :
    Joined f f' :=
  Quotient.exact ((F.isWeakHomotopyEquiv_eval B hB).1.1 (a₁ := ZerothHomotopy.mk f)
    (a₂ := ZerothHomotopy.mk f') (ZerothHomotopy.sound h.somePath))

/-- `[t]` has an additive inverse in `π₀S{t}`: there is `w` with `[t] + w = z` for an additive
zero `z` of `π₀S{t}` (false for the free `(C, G)`-space on a point, whose `π₀` is `ℕ[t]`).
Catalogue: ht-not-free-e-ring-on-a-generator. -/
theorem exists_pi0Add_gen_eq_zero :
    ∃ z w : ZerothHomotopy F.obj.carrier,
      F.obj.pi0Add (.mk F.gen) w = z ∧ ∀ x, F.obj.pi0Add z x = x := by
  obtain ⟨R⟩ := F.grouplike
  refine ⟨R.equiv 0, R.equiv (-R.equiv.symm (.mk F.gen)), ?_, fun x => ?_⟩
  · have h : R.equiv (R.equiv.symm (.mk F.gen) + -R.equiv.symm (.mk F.gen)) = R.equiv 0 := by
      rw [add_neg_cancel]
    rw [R.map_add, Equiv.apply_symm_apply] at h
    exact h
  · have h := R.map_add 0 (R.equiv.symm x)
    rw [zero_add, Equiv.apply_symm_apply] at h
    exact h.symm

/-- Evaluation at `t` into discrete `ℤ` hits every integer. -/
private theorem exists_hom_int_gen_eq (n : ℤ) :
    ∃ f : Hom F.obj (ofCommRing P (ULift.{u} ℤ)), ULift.down (f.toContinuousMap F.gen) = n := by
  obtain ⟨f, hf⟩ := F.exists_hom_joined_gen (ofCommRing P (ULift.{u} ℤ))
    ⟨pi0RingOfCommRing _⟩ (ULift.up.{u} n : ULift.{u} ℤ)
  exact ⟨f, congrArg ULift.down (eq_of_joined_ofCommRing hf)⟩

/-- `[t]` is neither `[0]` nor `[1]` in `π₀S{t}`: there are `E∞` maps `S{t} → ℤ` (discrete) with
`f(t) = 1` and with `f(t) = 0`, while every `E∞` map keeps `0` and `1`. This excludes the point
and every candidate whose generator is (up to a path) a constant.
Catalogue: ht-not-free-e-ring-on-a-generator. -/
theorem mk_gen_ne_pi0Zero_and_ne_pi0One :
    ZerothHomotopy.mk F.gen ≠ F.obj.pi0Zero ∧ ZerothHomotopy.mk F.gen ≠ F.obj.pi0One := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := exists_hom_int_gen_eq F 1
    have h2 := congrArg ULift.down ((eq_of_joined_ofCommRing
      ((mk_eq_iff.1 h).map f.toContinuousMap.continuous)).trans
        ((hom_map_zero f).trans (ofCommRing_zero (R := ULift.{u} ℤ))))
    rw [hf] at h2
    exact one_ne_zero h2
  · intro h
    obtain ⟨f, hf⟩ := exists_hom_int_gen_eq F 0
    have h2 := congrArg ULift.down ((eq_of_joined_ofCommRing
      ((mk_eq_iff.1 h).map f.toContinuousMap.continuous)).trans
        ((map_one f).trans (ofCommRing_one (R := ULift.{u} ℤ))))
    rw [hf] at h2
    exact zero_ne_one h2

/-- `S{t}` is not the one-point `E∞`-ring (the zero ring `PUnit` with its discrete topology).
Catalogue: ht-not-free-e-ring-on-a-generator. -/
theorem obj_ne_ofCommRing_punit : F.obj ≠ ofCommRing P PUnit.{u + 1} := by
  intro h
  have : Subsingleton F.obj.carrier := by
    rw [h]; exact (inferInstance : Subsingleton PUnit.{u + 1})
  exact (mk_gen_ne_pi0Zero_and_ne_pi0One F).1 (congrArg ZerothHomotopy.mk (Subsingleton.elim _ _))

/-- `S{t}` is not the discrete `E∞`-ring `ℤ`, whatever the generator: evaluation at `t = n` is not
onto `ℤ`, since the only `E∞` map `ℤ → ℤ` is the identity (`π₀S{t} = ℤ[t]`, not `ℤ`).
Catalogue: ht-not-free-e-ring-on-a-generator. -/
theorem obj_ne_ofCommRing_int : F.obj ≠ ofCommRing P (ULift.{u} ℤ) := by
  obtain ⟨obj, hg, gen, h⟩ := F
  intro hF
  change obj = _ at hF
  subst hF
  obtain ⟨f, hf⟩ := (exists_hom_joined_gen ⟨_, hg, gen, h⟩) (ofCommRing P (ULift.{u} ℤ))
    ⟨pi0RingOfCommRing _⟩ (ULift.up.{u} (ULift.down gen + 1) : ULift.{u} ℤ)
  have e := congrArg ULift.down (eq_of_joined_ofCommRing hf)
  have h' := hom_int_apply f (ULift.down gen)
  change ULift.down (f.toContinuousMap gen) = _ at e
  change ULift.down (f.toContinuousMap gen) = _ at h'
  have h3 : ULift.down gen + 1 = ULift.down gen := e.symm.trans h'
  omega

/-- Uniqueness of `S{t}`: any two free `E∞`-rings on one generator are joined by `E∞` maps
`f : S{t} → S{t}'`, `g : S{t}' → S{t}` carrying `t` to `t'` and `t'` to `t` up to a path, whose
composites are joined to the identities in the mapping spaces.
Catalogue: ht-not-free-e-ring-on-a-generator. -/
theorem exists_hom_joined_comp_id (G : FreeOnOneGenerator P) :
    ∃ (f : Hom F.obj G.obj) (g : Hom G.obj F.obj),
      Joined (f.toContinuousMap F.gen) G.gen ∧ Joined (g.toContinuousMap G.gen) F.gen ∧
        Joined (g.comp f) (Hom.id F.obj) ∧ Joined (f.comp g) (Hom.id G.obj) := by
  obtain ⟨f, hf⟩ := F.exists_hom_joined_gen G.obj G.grouplike G.gen
  obtain ⟨g, hg⟩ := G.exists_hom_joined_gen F.obj F.grouplike F.gen
  refine ⟨f, g, hf, hg, ?_, ?_⟩
  · exact F.joined_of_joined_gen F.obj F.grouplike _ _
      ((hf.map g.toContinuousMap.continuous).trans hg)
  · exact G.joined_of_joined_gen G.obj G.grouplike _ _
      ((hg.map f.toContinuousMap.continuous).trans hf)

/-- The multiplicative map `π₀S{t} → ℤ` of evaluation at `t = 1`: no power of `[t]` is zero in any
ring structure on `π₀S{t}`. -/
private theorem pow_gen_ne_zero (R : F.obj.Pi0Ring) (n : ℕ) :
    R.equiv.symm (.mk F.gen) ^ n ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_hom_int_gen_eq F 1
  obtain ⟨ca, hca⟩ := exists_pi0Add_mk (P := P)
  obtain ⟨cm, hcm⟩ := exists_pi0Mul_mk (P := P)
  let ψ : ZerothHomotopy F.obj.carrier → ℤ := ZerothHomotopy.lift
    (fun a => ULift.down (f.toContinuousMap a))
    (fun _ _ p => congrArg ULift.down
      (eq_of_joined_ofCommRing ⟨p.map f.toContinuousMap.continuous⟩))
  have hadd : ∀ x y, ψ (F.obj.pi0Add x y) = ψ x + ψ y := by
    intro x y
    induction x with | mk a => ?_
    induction y with | mk b => ?_
    rw [hca]
    change ULift.down (f.toContinuousMap (F.obj.addAct.act ca ![a, b])) = _
    rw [f.isHom_add]
    exact congrArg ULift.down
      ((ofCommRing_add_act (R := ULift.{u} ℤ) ca _).trans (Fin.sum_univ_two _))
  have hmul : ∀ x y, ψ (F.obj.pi0Mul x y) = ψ x * ψ y := by
    intro x y
    induction x with | mk a => ?_
    induction y with | mk b => ?_
    rw [hcm]
    change ULift.down (f.toContinuousMap (F.obj.mulAct.act cm ![a, b])) = _
    rw [f.isHom_mul]
    exact congrArg ULift.down
      ((ofCommRing_mul_act (R := ULift.{u} ℤ) cm _).trans (Fin.prod_univ_two _))
  let r := R.equiv.symm (.mk F.gen)
  have hr : ψ (R.equiv r) = 1 := by
    rw [Equiv.apply_symm_apply]; exact hf
  have h1 : ψ (R.equiv 1) = 1 := by
    have := hmul (R.equiv 1) (R.equiv r)
    rw [← R.map_mul, one_mul, hr, mul_one] at this
    exact this.symm
  have h0 : ψ (R.equiv 0) = 0 := by
    have := hadd (R.equiv 0) (R.equiv 0)
    rw [← R.map_add, add_zero] at this
    omega
  have hpow : ∀ k : ℕ, ψ (R.equiv (r ^ k)) = 1 := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact h1
    | succ k ih => rw [pow_succ, R.map_mul, hmul, ih, hr, mul_one]
  intro hn
  have := hpow n
  rw [show r ^ n = 0 from hn, h0] at this
  exact zero_ne_one this

/-- `S{t^{±1}}` inverts `t`: the localization map `S{t} → S{t^{±1}}` carries `[t]` to a unit
of `π₀S{t^{±1}}`.
Catalogue: ht-not-free-e-ring-on-a-generator. -/
theorem Laurent.inverts_gen (L : F.Laurent) : L.map.InvertsPi0 (.mk F.gen) :=
  L.isLocalization.some.inverts

/-- Every `E∞` map `g : S{t^{±1}} → B` carries `t` to a unit of `π₀B`, so evaluation at `t` lands
in `GL₁(B)` (the inclusion half of the equivalence `Map_CAlg(S{t^{±1}}, B) ≃ GL₁(B)`).
Catalogue: ht-not-free-e-ring-on-a-generator. -/
theorem Laurent.exists_pi0Mul_gen_eq_one (L : F.Laurent) (B : EInfinityRingSpace P)
    (g : Hom L.obj B) :
    ∃ w, B.pi0Mul (.mk (g.toContinuousMap (L.map.toContinuousMap F.gen))) w = .mk B.one := by
  obtain ⟨w, hw⟩ := Laurent.inverts_gen F L F.gen rfl
  obtain ⟨w, rfl⟩ := ZerothHomotopy.mk_surjective w
  refine ⟨.mk (g.toContinuousMap w), ?_⟩
  rw [pi0Mul_mk_map, hw]
  exact congrArg ZerothHomotopy.mk (map_one g)

/-- Evaluation at the image of `t`, `Map_CAlg(S{t^{±1}}, B) → GL₁(B)`, where `GL₁(B)` is the
subspace of the points of `B` lying over units of `π₀B`.
Catalogue: ht-not-free-e-ring-on-a-generator. -/
def Laurent.evalGL1 (L : F.Laurent) (B : EInfinityRingSpace P) :
    C(Hom L.obj B, {b : B.carrier // ∃ w, B.pi0Mul (.mk b) w = .mk B.one}) :=
  ⟨fun g => ⟨g.toContinuousMap (L.map.toContinuousMap F.gen),
      Laurent.exists_pi0Mul_gen_eq_one F L B g⟩,
    ((continuous_eval_const _).comp continuous_induced_dom).subtype_mk _⟩

/-- The statement `Map_CAlg(S{t^{±1}}, B) ≃ GL₁(B)` on path components: for every grouplike `B`,
evaluation at the image of `t`, `Map_CAlg(S{t^{±1}}, B) → GL₁(B)`, is a bijection on `π₀`. It
factors as precomposition with `S{t} → S{t^{±1}}` (a `π₀`-bijection onto the maps inverting `[t]`,
by the law of `Laurent`) followed by evaluation at `t` (a `π₀`-bijection from those maps onto
`GL₁(B)`, by the law of `S{t}`).
Catalogue: ht-not-free-e-ring-on-a-generator. -/
theorem Laurent.bijective_pi0_evalGL1 (L : F.Laurent) (B : EInfinityRingSpace P)
    (hB : Nonempty B.Pi0Ring) :
    Function.Bijective (ZerothHomotopy.lift (ZerothHomotopy.mk ∘ Laurent.evalGL1 F L B)
      fun _ _ p => ZerothHomotopy.sound (p.map (Laurent.evalGL1 F L B).continuous)) := by
  have hU : ∀ b b' : B.carrier, Joined b b' →
      b ∈ {b : B.carrier | ∃ w, B.pi0Mul (.mk b) w = .mk B.one} →
        b' ∈ {b : B.carrier | ∃ w, B.pi0Mul (.mk b) w = .mk B.one} := by
    rintro b b' h ⟨w, hw⟩
    exact ⟨w, (mk_eq_iff.2 h) ▸ hw⟩
  have hI : ∀ f f' : Hom F.obj B, Joined f f' →
      f ∈ {f : Hom F.obj B | f.InvertsPi0 (.mk F.gen)} →
        f' ∈ {f : Hom F.obj B | f.InvertsPi0 (.mk F.gen)} := by
    intro f f' h hf a ha
    obtain ⟨w, hw⟩ := hf a ha
    refine ⟨w, ?_⟩
    have e : ZerothHomotopy.mk (f.toContinuousMap a) = .mk (f'.toContinuousMap a) :=
      mk_eq_iff.2 (h.map ((continuous_eval_const a).comp continuous_induced_dom))
    exact e ▸ hw
  have hL := (L.isWeakHomotopyEquiv_precomp B hB).1
  constructor
  · intro x y hxy
    obtain ⟨g, rfl⟩ := ZerothHomotopy.mk_surjective x
    obtain ⟨g', rfl⟩ := ZerothHomotopy.mk_surjective y
    have h : Joined (Laurent.evalGL1 F L B g) (Laurent.evalGL1 F L B g') := mk_eq_iff.1 hxy
    have hJ : Joined (g.comp L.map) (g'.comp L.map) :=
      F.joined_of_joined_gen B hB _ _ (h.map continuous_subtype_val)
    exact hL.1 (a₁ := ZerothHomotopy.mk g) (a₂ := ZerothHomotopy.mk g')
      (mk_eq_iff.2 (joined_subtype_of_joined hI hJ))
  · intro y
    obtain ⟨⟨b, hb⟩, rfl⟩ := ZerothHomotopy.mk_surjective y
    obtain ⟨f, hf⟩ := F.exists_hom_joined_gen B hB b
    have hfi : f.InvertsPi0 (.mk F.gen) := fun a ha => by
      obtain ⟨w, hw⟩ := hb
      refine ⟨w, ?_⟩
      have e : ZerothHomotopy.mk (f.toContinuousMap a) = .mk b :=
        mk_eq_iff.2 (((mk_eq_iff.1 ha).map f.toContinuousMap.continuous).trans hf)
      exact e ▸ hw
    obtain ⟨x, hx⟩ := hL.2 (ZerothHomotopy.mk ⟨f, hfi⟩)
    obtain ⟨g, rfl⟩ := ZerothHomotopy.mk_surjective x
    have hJ := (mk_eq_iff.1 hx).map (((continuous_eval_const F.gen).comp
      continuous_induced_dom).comp continuous_subtype_val)
    exact ⟨ZerothHomotopy.mk g, mk_eq_iff.2 (joined_subtype_of_joined hU
      (x := Laurent.evalGL1 F L B g) (y := ⟨b, hb⟩) (hJ.trans hf))⟩

/-- `[t]` is not a unit of `π₀S{t}` (evaluate at `t = 0` into discrete `ℤ`), while its image in
`π₀S{t^{±1}}` is: the localization map `S{t} → S{t^{±1}}` is not a `π₀`-isomorphism.
Catalogue: ht-not-free-e-ring-on-a-generator. -/
theorem Laurent.not_pi0Unit_gen_and_inverts_gen (L : F.Laurent) :
    (¬ ∃ w, F.obj.pi0Mul (.mk F.gen) w = F.obj.pi0One) ∧ L.map.InvertsPi0 (.mk F.gen) := by
  refine ⟨?_, Laurent.inverts_gen F L⟩
  rintro ⟨w, hw⟩
  obtain ⟨w, rfl⟩ := ZerothHomotopy.mk_surjective w
  obtain ⟨c, hc⟩ := exists_pi0Mul_mk (P := P)
  obtain ⟨f, hf⟩ := exists_hom_int_gen_eq F 0
  rw [hc] at hw
  have h := eq_of_joined_ofCommRing ((mk_eq_iff.1 hw).map f.toContinuousMap.continuous)
  rw [f.isHom_mul, map_one] at h
  have h3 : @Eq (ULift.{u} ℤ)
      (∏ i, (fun i => (show ULift.{u} ℤ from (⇑f.toContinuousMap ∘ ![F.gen, w]) i)) i) 1 :=
    (ofCommRing_mul_act (R := ULift.{u} ℤ) c _).symm.trans
      (h.trans (ofCommRing_one (R := ULift.{u} ℤ)))
  rw [Fin.prod_univ_two] at h3
  have h2 := congrArg ULift.down h3
  change ULift.down (f.toContinuousMap F.gen) * ULift.down (f.toContinuousMap w) = 1 at h2
  rw [hf, zero_mul] at h2
  exact zero_ne_one h2

/-- `S{t^{±1}}` is not the zero ring: `π₀S{t^{±1}} = (π₀S{t})[t⁻¹]` has two distinct points,
because no power of `[t]` vanishes in `π₀S{t}` (evaluate at `t = 1` into discrete `ℤ`). A
localization at `[0]`, or at a nilpotent class, fails this.
Catalogue: ht-not-free-e-ring-on-a-generator. -/
theorem Laurent.nontrivial_pi0 (L : F.Laurent) : Nontrivial (ZerothHomotopy L.obj.carrier) := by
  obtain ⟨ls⟩ := L.isLocalization
  let _ := ls.φ.hom.toAlgebra
  have hloc := ls.isLocalization
  have hS : Nontrivial ls.S.ring := by
    rw [← not_subsingleton_iff_nontrivial,
      IsLocalization.subsingleton_iff (M := Submonoid.powers (ls.R.equiv.symm (.mk F.gen)))]
    rintro ⟨n, hn⟩
    exact pow_gen_ne_zero F ls.R n hn
  exact ls.S.equiv.symm.nontrivial

end FreeOnOneGenerator

end EInfinityRingSpace

