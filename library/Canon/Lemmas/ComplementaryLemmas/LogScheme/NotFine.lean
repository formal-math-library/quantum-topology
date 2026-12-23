import Canon.Lemmas.ComplementaryLemmas.LogScheme.Cusp

/-!
# Log étale maps need not lift against log structures without cancellation

The morphism `specMap (cuspToFat k)` is log étale: its monoids have the same group of fractions. It
lifts uniquely against strict square-zero immersions `T₀ → T` if `M_T` allows cancellation. Here is
a strict square-zero immersion of one-point log schemes, over a field of characteristic not two, for
which there is no lift: in `M_T` the sections `(1, 2)` and `(1 + ε, 3)` have
`(1, 2)³ = (1 + ε, 3)²`, but they are not the square and the cube of one section.
-/

universe u

open CategoryTheory AlgebraicGeometry DualNumber TrivSqZeroExt

namespace ComplementaryLemmas.Cusp

section Monoid

variable {R S : Type u} [CommRing R] [CommRing S] (π : R →+* S)

/-- The pairs `(a, n)` and `(b, n)` are identified if `n ≥ 4` and `a`, `b` have the same image. -/
def brokenCon : Con (Rˣ × Multiplicative ℕ) where
  r p q := p.2 = q.2 ∧ π p.1 = π q.1 ∧ (p.1 = q.1 ∨ 4 ≤ p.2.toAdd)
  iseqv :=
    { refl _ := ⟨rfl, rfl, .inl rfl⟩
      symm := by
        rintro ⟨a, n⟩ ⟨b, _⟩ ⟨rfl, h, h'⟩
        exact ⟨rfl, h.symm, h'.imp_left Eq.symm⟩
      trans := by
        rintro ⟨a, n⟩ ⟨b, _⟩ ⟨c, _⟩ ⟨rfl, h, h'⟩ ⟨rfl, g, g'⟩
        refine ⟨rfl, h.trans g, ?_⟩
        rcases h' with rfl | h'
        · exact g'
        · exact .inr h' }
  mul' := by
    rintro ⟨a, n⟩ ⟨b, _⟩ ⟨c, m⟩ ⟨d, _⟩ ⟨rfl, h, h'⟩ ⟨rfl, g, g'⟩
    refine ⟨rfl, by simp_all, ?_⟩
    rcases h' with rfl | h'
    · rcases g' with rfl | g'
      · exact .inl rfl
      · exact .inr (le_add_left g')
    · exact .inr (le_add_right h')

/-- The log ring `R` with the monoid of `brokenCon`, which does not allow cancellation. -/
noncomputable def brokenRing [Nontrivial R] : LogRing.{u} where
  ring := .of R
  monoid := .of (brokenCon π).Quotient
  α := (brokenCon π).lift ((Units.coeHom R).coprod (powersHom R 0)) <| by
    rintro ⟨a, n⟩ ⟨b, _⟩ ⟨rfl, -, rfl | h⟩
    · rfl
    · have h0 : (0 : R) ^ n.toAdd = 0 := zero_pow (Nat.ne_of_gt (lt_of_lt_of_le (by simp) h))
      change (a : R) * 0 ^ n.toAdd = b * 0 ^ n.toAdd
      rw [h0, mul_zero, mul_zero]
  bijOn_units := by
    have key (a : Rˣ) (n : Multiplicative ℕ) (h : IsUnit ((a : R) * 0 ^ n.toAdd)) : n = 1 :=
      eq_one_of_isUnit_pow not_isUnit_zero n (isUnit_of_mul_isUnit_right h)
    refine ⟨fun _ h ↦ h, fun p hp q hq hpq ↦ ?_,
      fun r hr ↦ ⟨(brokenCon π).mk' (hr.unit, 1), ?_, ?_⟩⟩
    · obtain ⟨⟨a, n⟩, rfl⟩ := (brokenCon π).mk'_surjective p
      obtain ⟨⟨b, m⟩, rfl⟩ := (brokenCon π).mk'_surjective q
      obtain rfl := key a n hp
      obtain rfl := key b m hq
      have : (a : R) * 0 ^ 0 = b * 0 ^ 0 := hpq
      obtain rfl : a = b := Units.ext (by simpa using this)
      rfl
    · change IsUnit (r * 0 ^ 0)
      simpa using hr
    · change r * 0 ^ 0 = r
      simp

end Monoid

/-- The log ring `S` with the chart `ℕ → S`, `1 ↦ 0`. -/
noncomputable abbrev zeroRing (S : Type u) [CommRing S] [Nontrivial S] : LogRing.{u} :=
  .ofChart (powersHom S 0) (eq_one_of_isUnit_pow not_isUnit_zero)

variable (k : Type u) [Field k]

/-- The value at the point of a function in `k[ε]`. -/
abbrev value : k[ε] →+* k := (fstHom k k k).toRingHom

instance subsingleton_spec_zeroRing : Subsingleton (Spec (zeroRing k).ring) :=
  inferInstanceAs (Subsingleton (Spec (.of k)))

instance subsingleton_spec_brokenRing : Subsingleton (Spec (brokenRing (value k)).ring) :=
  inferInstanceAs (Subsingleton (Spec (.of k[ε])))

/-- The map of log rings to the log point from its thickening that does not allow cancellation. -/
noncomputable def brokenToZero : (brokenRing (value k)).Hom (zeroRing k) where
  ring := CommRingCat.ofHom (value k)
  monoid := (brokenCon (value k)).lift
    ((Units.map (value k).toMonoidHom).prodMap (MonoidHom.id _)) <| by
      rintro ⟨a, n⟩ ⟨b, _⟩ ⟨rfl, h, -⟩
      exact Prod.ext (Units.ext h) rfl
  comm p := by
    obtain ⟨⟨a, n⟩, rfl⟩ := (brokenCon (value k)).mk'_surjective p
    change value k a * 0 ^ n.toAdd = value k (a * 0 ^ n.toAdd)
    rw [map_mul, map_pow, map_zero]

/-- The thickening of the log point given by `brokenToZero` is strict. -/
lemma isStrict_brokenToZero : (LogRing.specMap (brokenToZero k)).logMap.IsStrict := by
  refine LogRing.isStrict_specMap _ (fun ⟨a, n⟩ ↦ ?_) fun p q h ↦ ?_
  · exact ⟨(brokenCon (value k)).mk' (Units.map (inlHom k k).toMonoidHom a, n),
      Prod.ext (Units.ext rfl) rfl⟩
  · obtain ⟨⟨a, n⟩, rfl⟩ := (brokenCon (value k)).mk'_surjective p
    obtain ⟨⟨b, m⟩, rfl⟩ := (brokenCon (value k)).mk'_surjective q
    obtain ⟨h1, rfl⟩ := Prod.ext_iff.mp h
    have h1 : value k a = value k b := congrArg Units.val h1
    refine ⟨(brokenCon (value k)).mk' (a * b⁻¹, 1), ?_, ?_⟩
    · change value k (↑(a * b⁻¹) * 0 ^ 0) = 1
      rw [pow_zero, mul_one, Units.val_mul, map_mul, h1, ← map_mul, Units.mul_inv, map_one]
    · exact (congrArg (brokenCon (value k)).mk' (Prod.ext (by simp) (one_mul _).symm)).trans
        (map_mul (brokenCon (value k)).mk' (a * b⁻¹, 1) (b, n))

/-- The unit `1 + ε`. -/
def oneAddEps : k[ε]ˣ where
  val := 1 + ε
  inv := 1 - ε
  val_inv := by linear_combination (norm := ring_nf) -eps_mul_eps (R := k)
  inv_val := by linear_combination (norm := ring_nf) -eps_mul_eps (R := k)

/-- The unit `1 + ε` for `n = 3`, and `1` otherwise. -/
def threeUnit (n : Multiplicative ℕ) : k[ε]ˣ := if n.toAdd = 3 then oneAddEps k else 1

/-- The unit for `n = 0` is `1`. -/
lemma threeUnit_one : threeUnit k 1 = 1 := if_neg (by simp)

/-- The units `threeUnit k n` have the value `1` at the point. -/
lemma fst_threeUnit (n : Multiplicative ℕ) : fst (threeUnit k n : k[ε]) = 1 := by
  rw [threeUnit]
  split_ifs
  · change fst (1 + ε) = (1 : k)
    simp
  · simp

/-- The map of log rings with `2 ↦ (1, 2)` and `3 ↦ (1 + ε, 3)`. -/
noncomputable def cuspToBroken : (cuspRing k).Hom (brokenRing (value k)) where
  ring := CommRingCat.ofHom (algebraMap k k[ε])
  monoid :=
    { toFun p := (brokenCon (value k)).mk'
        (Units.map (algebraMap k k[ε]).toMonoidHom p.1 * threeUnit k p.2.1, p.2.1)
      map_one' := by
        have h : Units.map (algebraMap k k[ε]).toMonoidHom 1 * threeUnit k 1 = 1 := by
          rw [map_one, threeUnit_one, mul_one]
        exact (congrArg (fun a : k[ε]ˣ ↦ (brokenCon (value k)).mk' (a, 1)) h).trans
          (map_one (brokenCon (value k)).mk')
      map_mul' := by
        rintro ⟨u, m, hm⟩ ⟨v, n, hn⟩
        have hm : m.toAdd ≠ 1 := hm
        have hn : n.toAdd ≠ 1 := hn
        have key : threeUnit k (m * n) = threeUnit k m * threeUnit k n ∨ 4 ≤ (m * n).toAdd := by
          by_cases h0 : m.toAdd = 0
          · obtain rfl : m = 1 := h0
            simp [threeUnit_one]
          by_cases h0' : n.toAdd = 0
          · obtain rfl : n = 1 := h0'
            simp [threeUnit_one]
          · right
            change 4 ≤ m.toAdd + n.toAdd
            omega
        have comm (a b c d : k[ε]ˣ) : a * b * (c * d) = a * c * (b * d) := mul_mul_mul_comm a b c d
        refine Eq.trans ?_ (map_mul (brokenCon (value k)).mk' _ _)
        refine (brokenCon (value k)).eq.mpr ⟨rfl, ?_, key.imp_left fun h ↦
          (congrArg₂ (· * ·) (map_mul _ u v) h).trans (comm _ _ _ _)⟩
        change fst (algebraMap k k[ε] ↑(u * v) * (threeUnit k (m * n) : k[ε])) =
          fst (algebraMap k k[ε] u * (threeUnit k m : k[ε]) *
            (algebraMap k k[ε] v * (threeUnit k n : k[ε])))
        simp [fst_threeUnit, algebraMap_eq_inl] }
  comm := by
    rintro ⟨u, n, hn⟩
    have hn : n.toAdd ≠ 1 := hn
    change algebraMap k k[ε] u * (threeUnit k n : k[ε]) * 0 ^ n.toAdd =
      algebraMap k k[ε] (u * 0 ^ n.toAdd)
    by_cases h0 : n.toAdd = 0
    · obtain rfl : n = 1 := h0
      simp [threeUnit_one]
    · rw [zero_pow h0, zero_pow h0, mul_zero, mul_zero, map_zero]

/-- The map of log rings from the one of the chart `1 ↦ ε` to the one of the chart `1 ↦ 0`. -/
noncomputable def fatToZero : (fatRing k).Hom (zeroRing k) where
  ring := CommRingCat.ofHom (value k)
  monoid := (Units.map (value k).toMonoidHom).prodMap (MonoidHom.id (Multiplicative ℕ))
  comm := by
    rintro ⟨a, n⟩
    change value k (a : k[ε]) * 0 ^ n.toAdd = value k ((a : k[ε]) * (ε : k[ε]) ^ n.toAdd)
    rw [map_mul, map_pow]
    rfl

/-- The square of the log point, its thickening and the two charts commutes. -/
lemma comp_specMap_cuspToFat :
    (LogRing.specMap (fatToZero k)).comp (LogRing.specMap (cuspToFat k)) =
      (LogRing.specMap (brokenToZero k)).comp (LogRing.specMap (cuspToBroken k)) := by
  refine LogRing.comp_specMap_eq rfl fun ⟨u, n, hn⟩ ↦ Prod.ext (Units.ext ?_) rfl
  change value k (algebraMap k k[ε] u) = value k (algebraMap k k[ε] u * (threeUnit k n : k[ε]))
  simp [fst_threeUnit, algebraMap_eq_inl]

/-- The ideal of the log point in its thickening has square zero. -/
lemma ker_brokenToZero_sq :
    RingHom.ker (LogRing.specMap (brokenToZero k)).base.appTop.hom ^ 2 = ⊥ := by
  rw [pow_two, eq_bot_iff, Ideal.mul_le]
  have key (x : Γ(Spec (.of k[ε]), ⊤))
      (hx : (Spec.map (CommRingCat.ofHom (value k))).appTop x = 0) :
      ∃ r : k[ε], fst r = 0 ∧ LogRing.toOpen (.of k[ε]) ⊤ r = x := by
    have hp : (⊤ : (Spec (.of k[ε])).Opens) := ⟨IsLocalRing.closedPoint k[ε], trivial⟩
    obtain ⟨r, rfl⟩ := (LogRing.toOpen_bijective (.of k[ε]) hp).2 x
    refine ⟨r, (LogRing.toOpen_bijective (.of k) (U := ⊤)
      ⟨IsLocalRing.closedPoint k, trivial⟩).1 ?_, rfl⟩
    rw [map_zero, ← hx]
    exact (LogRing.map_app_toOpen (CommRingCat.ofHom (value k)) ⊤ r).symm
  intro x hx y hy
  obtain ⟨r, hr, rfl⟩ := key x hx
  obtain ⟨s, hs, rfl⟩ := key y hy
  have : r * s = 0 := TrivSqZeroExt.ext (by simp [hr]) (by simp [hr, hs])
  exact (map_mul _ r s).symm.trans ((congrArg _ this).trans (map_zero _))

/-- The map `2 ↦ (1, 2)`, `3 ↦ (1 + ε, 3)` does not factor through the chart `1 ↦ ε`. -/
lemma comp_cuspToFat_ne (h2 : (2 : k) ≠ 0) (g : (brokenRing (value k)).spec.Hom (fatRing k).spec) :
    g.comp (LogRing.specMap (cuspToFat k)) ≠ LogRing.specMap (cuspToBroken k) := by
  intro h
  have h' (p) : LogRing.values g ((cuspToFat k).monoid p) =
      (brokenRing (value k)).global ((cuspToBroken k).monoid p) :=
    (DFunLike.congr_fun (LogRing.values_comp_specMap g (cuspToFat k)) p).symm.trans
      ((DFunLike.congr_fun (congrArg LogRing.values h) p).trans (LogRing.specMap_global _ p))
  let e : (brokenRing (value k)).sections ⊤ →* (brokenCon (value k)).Quotient :=
    (Pi.evalMonoidHom _ ⟨IsLocalRing.closedPoint k[ε], trivial⟩).comp
      ((MonoidHom.snd _ _).comp (Submonoid.subtype _))
  let q : k[ε]ˣ × Multiplicative ℕ →* (brokenCon (value k)).Quotient := e.comp (LogRing.values g)
  have key (n : ℕ) (hn : Multiplicative.ofAdd n ∈ cuspMonoid) :
      q (1, .ofAdd 1) ^ n = (brokenCon (value k)).mk' (threeUnit k (.ofAdd n), .ofAdd n) := by
    have h1 : ((1 : k[ε]ˣ), Multiplicative.ofAdd 1) ^ n = (1, .ofAdd n) := by
      rw [Prod.pow_mk, one_pow, ← ofAdd_nsmul, smul_eq_mul, mul_one]
    have h2 : Units.map (algebraMap k k[ε]).toMonoidHom 1 * threeUnit k (.ofAdd n) =
        threeUnit k (.ofAdd n) := by rw [map_one, one_mul]
    have h3 : (cuspToFat k).monoid (1, ⟨.ofAdd n, hn⟩) = (1, .ofAdd n) :=
      Prod.ext (map_one (Units.map (algebraMap k k[ε]).toMonoidHom)) rfl
    rw [← map_pow, h1]
    have h4 := congrArg e (h' (1, ⟨.ofAdd n, hn⟩))
    rw [h3] at h4
    exact h4.trans (congrArg (fun u ↦ (brokenCon (value k)).mk' (u, .ofAdd n)) h2)
  obtain ⟨⟨w, n⟩, hw⟩ := (brokenCon (value k)).mk'_surjective (q (1, .ofAdd 1))
  have k2 := key 2 (show 2 ≠ 1 by decide)
  have k3 := key 3 (show 3 ≠ 1 by decide)
  rw [← hw, ← map_pow] at k2 k3
  have w2 : w ^ 2 = 1 := by
    obtain ⟨h1, -, h2⟩ := (brokenCon (value k)).eq.mp k2
    refine h2.elim (fun h ↦ h.trans (show threeUnit k (.ofAdd 2) = 1 from if_neg ?_)) fun h ↦ ?_
    · exact show ¬ 2 = 3 by decide
    · rw [h1] at h
      exact absurd h (show ¬ 4 ≤ 2 by decide)
  have w3 : w ^ 3 = oneAddEps k := by
    obtain ⟨h1, -, h2⟩ := (brokenCon (value k)).eq.mp k3
    refine h2.elim (fun h ↦ h.trans (show threeUnit k (.ofAdd 3) = _ from if_pos rfl)) fun h ↦ ?_
    rw [h1] at h
    exact absurd h (show ¬ 4 ≤ 3 by decide)
  have hw : w = oneAddEps k := by rw [← w3, pow_succ, w2, one_mul]
  rw [hw] at w2
  have h3 : snd ((1 + ε) ^ 2 : k[ε]) = snd (1 : k[ε]) :=
    congrArg (fun u : k[ε]ˣ ↦ snd (u : k[ε])) w2
  refine h2 ?_
  simpa [pow_two, one_add_one_eq_two] using h3

/-- Over a field of characteristic not two, there is a commutative square from a strict square-zero
immersion of affine log schemes to `specMap (cuspToFat k)` without a lift. -/
theorem exists_square_without_lift (h2 : (2 : k) ≠ 0) :
    ∃ (T₀ T : LogScheme.{u}) (i : T₀.Hom T) (a : T₀.Hom (fatRing k).spec)
      (b : T.Hom (cuspRing k).spec), IsAffine T.toScheme ∧ IsClosedImmersion i.base ∧
      i.logMap.IsStrict ∧ RingHom.ker i.base.appTop.hom ^ 2 = ⊥ ∧
      a.comp (LogRing.specMap (cuspToFat k)) = i.comp b ∧
      ¬ ∃ g : T.Hom (fatRing k).spec, i.comp g = a ∧ g.comp (LogRing.specMap (cuspToFat k)) = b :=
  ⟨_, _, LogRing.specMap (brokenToZero k), LogRing.specMap (fatToZero k),
    LogRing.specMap (cuspToBroken k), inferInstanceAs (IsAffine (Spec (.of k[ε]))),
    IsClosedImmersion.spec_of_surjective _ fun a ↦ ⟨inl a, rfl⟩, isStrict_brokenToZero k,
    ker_brokenToZero_sq k, comp_specMap_cuspToFat k, fun ⟨g, _, hg⟩ ↦ comp_cuspToFat_ne k h2 g hg⟩

end ComplementaryLemmas.Cusp
