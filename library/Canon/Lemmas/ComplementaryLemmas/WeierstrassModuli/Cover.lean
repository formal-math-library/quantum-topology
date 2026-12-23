import Canon.Lemmas.ComplementaryLemmas.WeierstrassModuli.Fibred

/-!
# Line bundles on the two parts of an open cover

`Spec R` is covered by the parts where `r` and `s` are inverted, for coprime `r` and `s`. Modules
over the two parts that agree on the intersection come from a module over `R`, which is a line
bundle when the two modules are line bundles.
-/

universe u

noncomputable section

namespace ComplementaryLemmas.LineBundle

open TensorProduct

section Away

variable {R S T L M N : Type u} [CommRing R] [CommRing S] [CommRing T] [AddCommGroup L]
  [AddCommGroup M] [AddCommGroup N] [Module R L] [Module S M] [Module T N]

/-- The semilinear map `g` over `f` inverts `t`: it is a localization at the powers of `t`. -/
structure IsAway (f : R →+* S) (t : R) (g : L →+ M) : Prop where
  isUnit : IsUnit (f t)
  surj (m : M) : ∃ (k : ℕ) (l : L), f t ^ k • m = g l
  inj (l : L) : g l = 0 → ∃ k : ℕ, t ^ k • l = 0

theorem isAway_of_isLocalization {f : R →+* S} {t : R}
    (h : letI := f.toAlgebra; IsLocalization.Away t S) : IsAway f t f.toAddMonoidHom := by
  let := f.toAlgebra
  refine ⟨IsLocalization.Away.algebraMap_isUnit t, fun m => ?_, fun l hl => ?_⟩
  · obtain ⟨k, a, h⟩ := IsLocalization.Away.surj t m
    exact ⟨k, a, (mul_comm _ _).trans h⟩
  · obtain ⟨⟨_, k, rfl⟩, h⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers t) S l).1 hl
    exact ⟨k, h⟩

theorem IsAway.isLocalization {f : R →+* S} {t : R} (h : IsAway f t f.toAddMonoidHom) :
    letI := f.toAlgebra; IsLocalization.Away t S := by
  let := f.toAlgebra
  refine ⟨⟨?_, fun z => ?_, fun {x y} hxy => ?_⟩⟩
  · rintro ⟨_, k, rfl⟩
    exact (map_pow f t k).symm ▸ h.isUnit.pow k
  · obtain ⟨k, l, hl⟩ := h.surj z
    exact ⟨(l, ⟨_, k, rfl⟩), by
      change z * f (t ^ k) = f l
      rw [map_pow, mul_comm]
      exact hl⟩
  · obtain ⟨k, hk⟩ := h.inj (x - y) (by
      change f (x - y) = 0
      rw [map_sub, sub_eq_zero]
      exact hxy)
    exact ⟨⟨_, k, rfl⟩, by
      rw [smul_eq_mul, mul_sub, sub_eq_zero] at hk
      exact hk⟩

/-- A map of line bundles over a localization is a localization. -/
theorem IsAway.line [Module.Invertible R L] [Module.Invertible S M] {f : R →+* S} {t : R}
    (hf : IsAway f t f.toAddMonoidHom) {g : L →+ M} (h : ∀ r x, g (r • x) = f r • g x)
    (hg : Submodule.span S (Set.range g) = ⊤) : IsAway f t g := by
  refine ⟨hf.isUnit, fun m => ?_, fun l hl => ?_⟩
  · have hm : m ∈ Submodule.span S (Set.range g) := hg ▸ trivial
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨l, rfl⟩ := hm
      exact ⟨0, l, by rw [pow_zero, one_smul]⟩
    | zero => exact ⟨0, 0, by rw [smul_zero, map_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨i, a, ha⟩ := hx
      obtain ⟨j, b, hb⟩ := hy
      refine ⟨i + j, t ^ j • a + t ^ i • b, ?_⟩
      rw [map_add, h, h, map_pow, map_pow, ← ha, ← hb, smul_smul, smul_smul, ← pow_add, ← pow_add,
        add_comm j i, smul_add]
    | smul s x _ hx =>
      obtain ⟨i, a, ha⟩ := hx
      obtain ⟨j, b, hb⟩ := hf.surj s
      refine ⟨i + j, b • a, ?_⟩
      change f t ^ j * s = f b at hb
      rw [h, ← hb, ← ha, smul_smul, smul_smul, pow_add]
      congr 1
      ring
  · let := f.toAlgebra
    have := hf.isLocalization
    let := Module.compHom M f
    have : IsScalarTower R S M := ⟨fun r s x => mul_smul (f r) s x⟩
    let G : L →ₗ[R] M := { g with map_smul' := h }
    have h1 (x : L) : G.liftBaseChange S (1 ⊗ₜ x) = g x := by
      rw [LinearMap.liftBaseChange_tmul, one_smul]
      rfl
    have hG : Function.Surjective (G.liftBaseChange S) := by
      refine LinearMap.range_eq_top.1 (top_unique (hg.ge.trans (Submodule.span_le.2 ?_)))
      rintro _ ⟨x, rfl⟩
      exact ⟨_, h1 x⟩
    have h2 : TensorProduct.mk R S L 1 l = 0 :=
      (Module.Invertible.bijective_of_surjective hG).1 ((h1 l).trans (hl.trans (map_zero _).symm))
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers t) _).1 h2
    exact ⟨k, hk⟩

end Away

section Away

variable {R S L M : Type u} [CommRing R] [CommRing S] [AddCommGroup L] [AddCommGroup M]
  [Module R L] [Module S M] {f : R →+* S} {g : L →+ M} {t : R}

theorem IsAway.span_eq_top (h : IsAway f t g) : Submodule.span S (Set.range g) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun m => ?_
  obtain ⟨k, l, hl⟩ := h.surj m
  obtain ⟨u, hu⟩ := h.isUnit.pow k
  rw [← inv_smul_smul u m, Units.smul_def u m, hu, hl]
  exact Submodule.smul_mem _ ((u⁻¹ : Sˣ) : S) (Submodule.subset_span ⟨l, rfl⟩)

/-- The inversion of a product, in two steps. -/
theorem IsAway.of_comp {C : Type u} [CommRing C] {s : R} {g : S →+* C}
    (hf : IsAway f t f.toAddMonoidHom)
    (h : IsAway (g.comp f) (t * s) (g.comp f).toAddMonoidHom) :
    IsAway g (f s) g.toAddMonoidHom := by
  have h0 := h.isUnit
  rw [map_mul, IsUnit.mul_iff] at h0
  refine ⟨h0.2, fun c => ?_, fun x hx => ?_⟩
  · obtain ⟨k, a, ha⟩ := h.surj c
    obtain ⟨u, hu⟩ := hf.isUnit.pow k
    refine ⟨k, ((u⁻¹ : Sˣ) : S) * f a, ?_⟩
    change g (f (t * s)) ^ k * c = g (f a) at ha
    change g (f s) ^ k * c = g _
    rw [map_mul g, ← ha, map_mul, map_mul, mul_pow, ← map_pow g (f t), ← hu, mul_assoc, ← mul_assoc,
      ← map_mul, Units.inv_mul, map_one, one_mul]
  · obtain ⟨k, w, hw⟩ := hf.surj x
    change f t ^ k * x = f w at hw
    change g x = 0 at hx
    obtain ⟨m, hm⟩ := h.inj w (by
      change g (f w) = 0
      rw [← hw, map_mul, hx, mul_zero])
    refine ⟨m, ((hf.isUnit.pow (m + k)).mul_right_eq_zero).1 ?_⟩
    have h1 := congrArg f hm
    rw [smul_eq_mul, map_mul, ← hw, map_pow, map_mul, map_zero, mul_pow] at h1
    rw [smul_eq_mul, ← h1, pow_add]
    ring

end Away

section Square

variable {R A B C W U V N : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [AddCommGroup W] [AddCommGroup U] [AddCommGroup V] [AddCommGroup N] [Module R W] [Module A U]
  [Module B V] [Module C N]

/-- A square of semilinear maps over the two parts of an open cover of `Spec R`, where `r` and `s`
are inverted, and their intersection. -/
structure IsCoverSquare (f₁ : R →+* A) (f₂ : R →+* B) (g₁ : A →+* C) (g₂ : B →+* C) (r s : R)
    (α : W →+ U) (β : W →+ V) (p : U →+ N) (q : V →+ N) : Prop where
  comm : p.comp α = q.comp β
  smul_α c w : α (c • w) = f₁ c • α w
  smul_β c w : β (c • w) = f₂ c • β w
  smul_p c u : p (c • u) = g₁ c • p u
  smul_q c v : q (c • v) = g₂ c • q v
  away_α : IsAway f₁ r α
  away_β : IsAway f₂ s β
  away_p : IsAway g₁ (f₁ s) p
  away_q : IsAway g₂ (f₂ r) q

variable {f₁ : R →+* A} {f₂ : R →+* B} {g₁ : A →+* C} {g₂ : B →+* C} {r s : R}
    {α : W →+ U} {β : W →+ V} {p : U →+ N} {q : V →+ N}

theorem IsCoverSquare.symm (h : IsCoverSquare f₁ f₂ g₁ g₂ r s α β p q) :
    IsCoverSquare f₂ f₁ g₂ g₁ s r β α q p :=
  ⟨h.comm.symm, h.smul_β, h.smul_α, h.smul_q, h.smul_p, h.away_β, h.away_α, h.away_q, h.away_p⟩

theorem IsCoverSquare.exists_pow (hR : g₁.comp f₁ = g₂.comp f₂)
    (h : IsCoverSquare f₁ f₂ g₁ g₂ r s α β p q) {u : U} {v : V} (huv : p u = q v) :
    ∃ (k : ℕ) (w : W), α w = f₁ (r ^ k) • u ∧ β w = f₂ (r ^ k) • v := by
  obtain ⟨k, w, hw⟩ := h.away_α.surj u
  have h1 : q (β w - f₂ (r ^ k) • v) = 0 := by
    rw [map_sub, sub_eq_zero, ← AddMonoidHom.comp_apply, ← h.comm, AddMonoidHom.comp_apply, ← hw,
      h.smul_q, ← huv, ← map_pow, h.smul_p]
    exact congrArg (· • p u) (DFunLike.congr_fun hR (r ^ k))
  obtain ⟨m, hm⟩ := h.away_q.inj _ h1
  refine ⟨m + k, r ^ m • w, ?_, ?_⟩
  · rw [h.smul_α, ← hw, smul_smul, ← map_pow, ← map_mul, pow_add]
  · rw [h.smul_β, pow_add, map_mul, mul_smul, ← sub_eq_zero, ← smul_sub, map_pow]
    exact hm

/-- Sections over the two parts that agree on the intersection glue. -/
theorem IsCoverSquare.exists_glue (hR : g₁.comp f₁ = g₂.comp f₂) (hrs : IsCoprime r s)
    (h : IsCoverSquare f₁ f₂ g₁ g₂ r s α β p q) {u : U} {v : V} (huv : p u = q v) :
    ∃ w : W, α w = u ∧ β w = v := by
  obtain ⟨k, w, hwu, hwv⟩ := h.exists_pow hR huv
  obtain ⟨l, z, hzv, hzu⟩ := h.symm.exists_pow hR.symm huv.symm
  obtain ⟨c, d, hcd⟩ := hrs.pow (m := k) (n := l)
  refine ⟨c • w + d • z, ?_, ?_⟩
  · rw [map_add, h.smul_α, h.smul_α, hwu, hzu, smul_smul, smul_smul, ← map_mul, ← map_mul,
      ← add_smul, ← map_add, hcd, map_one, one_smul]
  · rw [map_add, h.smul_β, h.smul_β, hwv, hzv, smul_smul, smul_smul, ← map_mul, ← map_mul,
      ← add_smul, ← map_add, hcd, map_one, one_smul]

/-- A section that vanishes on both parts is zero. -/
theorem IsCoverSquare.eq_zero (hrs : IsCoprime r s) (h : IsCoverSquare f₁ f₂ g₁ g₂ r s α β p q)
    {w : W} (hα : α w = 0) (hβ : β w = 0) : w = 0 := by
  obtain ⟨k, hk⟩ := h.away_α.inj w hα
  obtain ⟨l, hl⟩ := h.away_β.inj w hβ
  obtain ⟨c, d, hcd⟩ := hrs.pow (m := k) (n := l)
  rw [← one_smul R w, ← hcd, add_smul, mul_smul, mul_smul, hk, hl, smul_zero, smul_zero, add_zero]

/-- A section over the intersection is a sum of sections over the two parts. -/
theorem exists_add (hR : g₁.comp f₁ = g₂.comp f₂) (hrs : IsCoprime r s)
    (hp : IsAway g₁ (f₁ s) p) (hq : IsAway g₂ (f₂ r) q) (smul_p : ∀ c u, p (c • u) = g₁ c • p u)
    (smul_q : ∀ c v, q (c • v) = g₂ c • q v) (n : N) : ∃ u v, n = p u + q v := by
  obtain ⟨k, u, hu⟩ := hp.surj n
  obtain ⟨l, v, hv⟩ := hq.surj n
  obtain ⟨c, d, hcd⟩ := hrs.pow (m := l) (n := k)
  refine ⟨f₁ d • u, f₂ c • v, ?_⟩
  have h1 (x : R) : g₂ (f₂ x) = g₁ (f₁ x) := (DFunLike.congr_fun hR x).symm
  rw [smul_p, smul_q, ← hu, ← hv, h1, h1, smul_smul, smul_smul, ← map_pow, ← map_pow, ← map_pow,
    ← map_pow, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← add_smul, ← map_add, ← map_add,
    add_comm, hcd, map_one, map_one, one_smul]

end Square

section Invertible

variable {R L : Type u} [CommRing R] [AddCommGroup L] [Module R L]

theorem dual_smul_comm [Module.Invertible R L] (φ : Module.Dual R L) (x y : L) :
    φ x • y = φ y • x := by
  have h := congrArg (TensorProduct.lid R L ∘ φ.rTensor L) (Module.Invertible.tmul_comm (R := R)
    (m₁ := x) (m₂ := y))
  simpa using h

/-- A module is a line bundle when it has rank at most one and is generated locally. -/
theorem invertible_of_dual (h₁ : ∀ (φ : Module.Dual R L) (x y : L), φ x • y = φ y • x)
    (h₂ : (1 : R) ∈ LinearMap.range (contractLeft R L)) : Module.Invertible R L := by
  have h₃ (φ ψ : Module.Dual R L) (x : L) : φ x • ψ = ψ x • φ := by
    ext y
    change φ x * ψ y = ψ x * φ y
    rw [← smul_eq_mul, ← map_smul, h₁, map_smul, smul_eq_mul, mul_comm]
  have h₄ (φ : Module.Dual R L) (x : L) (t : Module.Dual R L ⊗[R] L) :
      φ x • t = contractLeft R L t • φ ⊗ₜ[R] x := by
    induction t with
    | zero => rw [smul_zero, map_zero, zero_smul]
    | add a b ha hb => rw [smul_add, ha, hb, map_add, add_smul]
    | tmul ψ y =>
      rw [contractLeft_apply, ← TensorProduct.tmul_smul, h₁, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', h₃, TensorProduct.smul_tmul']
  have h₅ (a t : Module.Dual R L ⊗[R] L) (ht : contractLeft R L t = 0) :
      contractLeft R L a • t = 0 := by
    induction a with
    | zero => rw [map_zero, zero_smul]
    | add a b ha hb => rw [map_add, add_smul, ha, hb, add_zero]
    | tmul ψ y => rw [contractLeft_apply, h₄, ht, zero_smul]
  obtain ⟨a, ha⟩ := h₂
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun c => ⟨c • a, ?_⟩⟩
  · rw [← one_smul R t, ← ha, h₅ a t ht]
  · rw [map_smul, ha, smul_eq_mul, mul_one]

end Invertible

section Lift

variable {R S T L M N : Type u} [CommRing R] [CommRing S] [CommRing T] [AddCommGroup L]
  [AddCommGroup M] [AddCommGroup N] [Module R L] [Module S M] [Module T N]

/-- The universal property of a localization, for semilinear maps. -/
theorem IsAway.exists_lift {f : R →+* S} {t : R} (hf : IsAway f t f.toAddMonoidHom) {g : L →+ M}
    (h : ∀ r x, g (r • x) = f r • g x) (hg : IsAway f t g) (k : S →+* T) (p : L →+ N)
    (hp : ∀ r x, p (r • x) = k (f r) • p x) :
    ∃ q : M →+ N, (∀ s y, q (s • y) = k s • q y) ∧ q.comp g = p := by
  let := Module.compHom M f
  let := Module.compHom N (k.comp f)
  let G : L →ₗ[R] M := { g with map_smul' := h }
  let P : L →ₗ[R] N := { p with map_smul' := hp }
  have hu {E : Type u} [AddCommGroup E] [Module R E]
      (h : ∀ k : ℕ, Function.Bijective fun x : E => t ^ k • x) (x : Submonoid.powers t) :
      IsUnit (algebraMap R (Module.End R E) x) := by
    obtain ⟨_, k, rfl⟩ := x
    exact (Module.End.isUnit_iff _).2 (h k)
  have : IsLocalizedModule (Submonoid.powers t) G := by
    refine ⟨hu fun k => ?_, fun m => ?_, fun {x y} hxy => ?_⟩
    · have h1 : Function.Bijective fun x : M => f (t ^ k) • x := by
        rw [map_pow]
        exact IsUnit.smul_bijective (hg.isUnit.pow k)
      exact h1
    · obtain ⟨k, l, hl⟩ := hg.surj m
      exact ⟨(l, ⟨_, k, rfl⟩), (congrArg (· • m) (map_pow f t k)).trans hl⟩
    · obtain ⟨k, hk⟩ := hg.inj (x - y) ((map_sub g x y).trans (sub_eq_zero.2 hxy))
      exact ⟨⟨_, k, rfl⟩, sub_eq_zero.1 ((smul_sub _ x y).symm.trans hk)⟩
  have hN := hu (E := N) fun i => by
    have h1 : Function.Bijective fun x : N => k (f (t ^ i)) • x := by
      rw [map_pow, map_pow]
      exact IsUnit.smul_bijective ((hg.isUnit.map k).pow i)
    exact h1
  let Q := IsLocalizedModule.lift (Submonoid.powers t) G P hN
  have hQ (x : L) : Q (g x) = p x := IsLocalizedModule.lift_apply _ G P hN x
  refine ⟨Q.toAddMonoidHom, fun s y => ?_, AddMonoidHom.ext hQ⟩
  obtain ⟨i, a, ha⟩ := hf.surj s
  have hQs (r : R) (y : M) : Q (f r • y) = k (f r) • Q y := Q.map_smul r y
  have ha' : f (t ^ i) * s = f a := (congrArg (· * s) (map_pow f t i)).trans ha
  have h1 : k (f (t ^ i)) • Q (s • y) = k (f (t ^ i)) • k s • Q y := by
    rw [← hQs, smul_smul, smul_smul, ← map_mul, ha', hQs]
  rw [map_pow, map_pow] at h1
  exact ((hg.isUnit.map k).pow i).smul_left_cancel.1 h1

end Lift

section Square

variable {R A B C L P Q N : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [AddCommGroup L] [AddCommGroup P] [AddCommGroup Q] [AddCommGroup N] [Module R L] [Module A P]
  [Module B Q] [Module C N] {f₁ : R →+* A} {f₂ : R →+* B} {g₁ : A →+* C} {g₂ : B →+* C} {r s : R}
  {α : L →+ P} {β : L →+ Q} {p : P →+ N} {q : Q →+ N}

/-- Up to a power of `r`, a form on `N` comes from a form on `Q`. -/
theorem IsAway.exists_dual [Module.Invertible B Q] {t : B} (hg : IsAway g₂ t g₂.toAddMonoidHom)
    (smul_q : ∀ c v, q (c • v) = g₂ c • q v) (ψ : N →+ C)
    (hψ : ∀ (c : C) n, ψ (c • n) = c • ψ n) :
    ∃ (k : ℕ) (χ : Module.Dual B Q), ∀ v, g₂ (χ v) = g₂ t ^ k * ψ (q v) := by
  suffices H : ∀ z : Module.Dual B Q ⊗[B] Q, ∃ (k : ℕ) (χ : Module.Dual B Q),
      ∀ v, g₂ (χ v) = g₂ t ^ k * ψ (q (contractLeft B Q z • v)) by
    obtain ⟨z, hz⟩ := (Module.Invertible.bijective (R := B) (M := Q)).2 1
    obtain ⟨k, χ, h⟩ := H z
    exact ⟨k, χ, fun v => by rw [h, hz, one_smul]⟩
  intro z
  induction z with
  | zero => exact ⟨0, 0, fun v => by simp⟩
  | add a b ha hb =>
    obtain ⟨i, χ, hχ⟩ := ha
    obtain ⟨j, ω, hω⟩ := hb
    refine ⟨i + j, t ^ j • χ + t ^ i • ω, fun v => ?_⟩
    rw [map_add, add_smul, map_add, map_add, LinearMap.add_apply, map_add, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hχ, hω, map_pow, map_pow]
    ring
  | tmul χ m =>
    obtain ⟨k, b, hb⟩ := hg.surj (ψ (q m))
    refine ⟨k, b • χ, fun v => ?_⟩
    change g₂ t ^ k * _ = g₂ b at hb
    rw [contractLeft_apply, dual_smul_comm, smul_q, hψ, LinearMap.smul_apply, smul_eq_mul, map_mul,
      ← hb, smul_eq_mul]
    ring

/-- Up to a power of `r`, a form on the part of `L` where `r` is inverted comes from a form on
`L`. -/
theorem IsCoverSquare.exists_dual [Module.Invertible B Q]
    (h : IsCoverSquare f₁ f₂ g₁ g₂ r s α β p q)
    (hsq : IsCoverSquare f₁ f₂ g₁ g₂ r s f₁.toAddMonoidHom f₂.toAddMonoidHom g₁.toAddMonoidHom
      g₂.toAddMonoidHom)
    (hR : g₁.comp f₁ = g₂.comp f₂) (hrs : IsCoprime r s) (ψ : Module.Dual A P) :
    ∃ (k : ℕ) (φ : Module.Dual R L), ∀ l, f₁ (φ l) = f₁ r ^ k * ψ (α l) := by
  obtain ⟨ω, hω, hωp⟩ := IsAway.exists_lift hsq.away_p h.smul_p h.away_p (RingHom.id C)
    (g₁.toAddMonoidHom.comp ψ.toAddMonoidHom) fun c u => by
      change g₁ (ψ (c • u)) = g₁ c * g₁ (ψ u)
      rw [map_smul, smul_eq_mul, map_mul]
  obtain ⟨k, χ, hχ⟩ := IsAway.exists_dual hsq.away_q h.smul_q ω hω
  have H (l : L) : ∃ c : R, f₁ c = f₁ r ^ k * ψ (α l) ∧ f₂ c = χ (β l) := by
    refine hsq.exists_glue hR hrs ?_
    change g₁ _ = g₂ _
    have h1 : q (β l) = p (α l) := (DFunLike.congr_fun h.comm l).symm
    have h2 : ω (p (α l)) = g₁ (ψ (α l)) := DFunLike.congr_fun hωp (α l)
    have h3 : g₂ (f₂ r) = g₁ (f₁ r) := (DFunLike.congr_fun hR r).symm
    rw [hχ, h1, h2, h3, map_mul, map_pow]
  choose φ hφ₁ hφ₂ using H
  have uniq {a b : R} (h₁ : f₁ a = f₁ b) (h₂ : f₂ a = f₂ b) : a = b :=
    sub_eq_zero.1 (hsq.eq_zero hrs ((map_sub f₁ a b).trans (sub_eq_zero.2 h₁))
      ((map_sub f₂ a b).trans (sub_eq_zero.2 h₂)))
  refine ⟨k, { toFun := φ, map_add' := fun x y => uniq ?_ ?_, map_smul' := fun c x => uniq ?_ ?_ },
    hφ₁⟩
  · rw [hφ₁, map_add, map_add, map_add, mul_add, hφ₁, hφ₁]
  · rw [hφ₂, map_add, map_add, map_add, hφ₂, hφ₂]
  · rw [hφ₁, h.smul_α, map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul, map_mul, hφ₁]
    ring
  · rw [hφ₂, h.smul_β, map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul, map_mul, hφ₂]

/-- Some power of `r` is a sum of values of forms on `L`. -/
theorem IsCoverSquare.exists_pow_mem [Module.Invertible A P] [Module.Invertible B Q]
    (h : IsCoverSquare f₁ f₂ g₁ g₂ r s α β p q)
    (hsq : IsCoverSquare f₁ f₂ g₁ g₂ r s f₁.toAddMonoidHom f₂.toAddMonoidHom g₁.toAddMonoidHom
      g₂.toAddMonoidHom)
    (hR : g₁.comp f₁ = g₂.comp f₂) (hrs : IsCoprime r s) :
    ∃ k : ℕ, r ^ k ∈ LinearMap.range (contractLeft R L) := by
  have H (z : Module.Dual A P ⊗[A] P) : ∃ k : ℕ, ∃ c ∈ LinearMap.range (contractLeft R L),
      f₁ r ^ k * contractLeft A P z = f₁ c := by
    induction z with
    | zero => exact ⟨0, 0, zero_mem _, by simp⟩
    | add a b ha hb =>
      obtain ⟨i, c, hc, hca⟩ := ha
      obtain ⟨j, d, hd, hdb⟩ := hb
      refine ⟨i + j, r ^ j • c + r ^ i • d,
        add_mem (Submodule.smul_mem _ _ hc) (Submodule.smul_mem _ _ hd), ?_⟩
      rw [map_add, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, ← hca, ← hdb, map_pow,
        map_pow]
      ring
    | tmul ψ u =>
      obtain ⟨k, φ, hφ⟩ := h.exists_dual hsq hR hrs ψ
      obtain ⟨j, l, hl⟩ := h.away_α.surj u
      refine ⟨k + j, φ l, ⟨φ ⊗ₜ l, contractLeft_apply _ _⟩, ?_⟩
      rw [hφ, ← hl, map_smul, contractLeft_apply, smul_eq_mul, pow_add, mul_assoc]
  obtain ⟨z, hz⟩ := (Module.Invertible.bijective (R := A) (M := P)).2 1
  obtain ⟨k, c, hc, hk⟩ := H z
  obtain ⟨m, hm⟩ := hsq.away_α.inj (r ^ k - c) (by
    change f₁ _ = 0
    rw [map_sub, map_pow, ← hk, hz, mul_one, sub_self])
  refine ⟨m + k, ?_⟩
  rw [smul_eq_mul, mul_sub, ← pow_add, sub_eq_zero] at hm
  exact hm ▸ Submodule.smul_mem _ (r ^ m) hc

/-- A module that is a line bundle on both parts is a line bundle. -/
theorem IsCoverSquare.invertible [Module.Invertible A P] [Module.Invertible B Q]
    (h : IsCoverSquare f₁ f₂ g₁ g₂ r s α β p q)
    (hsq : IsCoverSquare f₁ f₂ g₁ g₂ r s f₁.toAddMonoidHom f₂.toAddMonoidHom g₁.toAddMonoidHom
      g₂.toAddMonoidHom)
    (hR : g₁.comp f₁ = g₂.comp f₂) (hrs : IsCoprime r s) : Module.Invertible R L := by
  refine invertible_of_dual (fun φ x y => ?_) ?_
  · have key {A P : Type u} [CommRing A] [AddCommGroup P] [Module A P] [Module.Invertible A P]
        {f : R →+* A} {α : L →+ P} {t : R} (hf : IsAway f t f.toAddMonoidHom)
        (h : ∀ r x, α (r • x) = f r • α x) (hα : IsAway f t α) : α (φ x • y - φ y • x) = 0 := by
      obtain ⟨χ, hχ, hχα⟩ := hf.exists_lift h hα (RingHom.id A)
        (f.toAddMonoidHom.comp φ.toAddMonoidHom) fun c u => by
          change f (φ (c • u)) = f c * f (φ u)
          rw [map_smul, smul_eq_mul, map_mul]
      let X : Module.Dual A P := { χ with map_smul' := hχ }
      have hX (l : L) : X (α l) = f (φ l) := DFunLike.congr_fun hχα l
      rw [map_sub, h, h, ← hX, ← hX, dual_smul_comm, sub_self]
    exact sub_eq_zero.1 (h.eq_zero hrs (key hsq.away_α h.smul_α h.away_α)
      (key hsq.away_β h.smul_β h.away_β))
  · obtain ⟨k, hk⟩ := h.exists_pow_mem hsq hR hrs
    obtain ⟨l, hl⟩ := h.symm.exists_pow_mem hsq.symm hR.symm hrs.symm
    obtain ⟨c, d, hcd⟩ := hrs.pow (m := k) (n := l)
    exact hcd ▸ add_mem (Submodule.smul_mem _ c hk) (Submodule.smul_mem _ d hl)

/-- Modules over the two parts that agree on the intersection glue. -/
theorem exists_isCoverSquare
    (hsq : IsCoverSquare f₁ f₂ g₁ g₂ r s f₁.toAddMonoidHom f₂.toAddMonoidHom g₁.toAddMonoidHom
      g₂.toAddMonoidHom)
    (hR : g₁.comp f₁ = g₂.comp f₂) (smul_p : ∀ c u, p (c • u) = g₁ c • p u)
    (smul_q : ∀ c v, q (c • v) = g₂ c • q v) (hp : IsAway g₁ (f₁ s) p) (hq : IsAway g₂ (f₂ r) q) :
    ∃ (L : ModuleCat.{u} R) (α : L →+ P) (β : L →+ Q), IsCoverSquare f₁ f₂ g₁ g₂ r s α β p q := by
  let := Module.compHom P f₁
  let := Module.compHom Q f₂
  have hR' (c : R) : g₁ (f₁ c) = g₂ (f₂ c) := DFunLike.congr_fun hR c
  let G : Submodule R (P × Q) :=
    { carrier := {x | p x.1 = q x.2}
      add_mem' := fun {x y} (hx : p _ = _) (hy : p _ = _) => by
        change p (x.1 + y.1) = q (x.2 + y.2)
        rw [map_add, map_add, hx, hy]
      zero_mem' := (map_zero p).trans (map_zero q).symm
      smul_mem' := fun c x (hx : p _ = _) => by
        change p (f₁ c • x.1) = q (f₂ c • x.2)
        rw [smul_p, smul_q, hx, hR'] }
  let α : G →+ P := (AddMonoidHom.fst P Q).comp G.toAddSubgroup.subtype
  let β : G →+ Q := (AddMonoidHom.snd P Q).comp G.toAddSubgroup.subtype
  refine ⟨ModuleCat.of R G, α, β, AddMonoidHom.ext fun w => w.2, fun _ _ => rfl, fun _ _ => rfl,
    smul_p, smul_q, ⟨hsq.away_α.isUnit, fun u => ?_, fun w hw => ?_⟩,
    ⟨hsq.away_β.isUnit, fun v => ?_, fun w hw => ?_⟩, hp, hq⟩
  · obtain ⟨k, v, hv⟩ := hq.surj (p u)
    refine ⟨k, ⟨(f₁ r ^ k • u, v), ?_⟩, rfl⟩
    change p (f₁ r ^ k • u) = q v
    rw [smul_p, map_pow, hR', hv]
  · obtain ⟨k, hk⟩ := hq.inj w.1.2 (w.2.symm.trans ((congrArg p hw).trans (map_zero p)))
    refine ⟨k, Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact (congrArg (f₁ (r ^ k) • ·) hw).trans (smul_zero _)
    · exact (congrArg (· • w.1.2) (map_pow f₂ r k)).trans hk
  · obtain ⟨k, u, hu⟩ := hp.surj (q v)
    refine ⟨k, ⟨(u, f₂ s ^ k • v), ?_⟩, rfl⟩
    change p u = q (f₂ s ^ k • v)
    rw [smul_q, map_pow, ← hR', hu]
  · obtain ⟨k, hk⟩ := hp.inj w.1.1 (w.2.trans ((congrArg q hw).trans (map_zero q)))
    refine ⟨k, Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact (congrArg (· • w.1.1) (map_pow f₁ s k)).trans hk
    · exact (congrArg (f₂ (s ^ k) • ·) hw).trans (smul_zero _)

end Square

end ComplementaryLemmas.LineBundle
