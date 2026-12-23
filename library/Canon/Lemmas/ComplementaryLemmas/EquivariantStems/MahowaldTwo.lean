import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.HopfMap

/-!
# The Mahowald invariant of two

Among the equivariant Mahowald invariants of the classes with geometric fixed points two, those of
the highest degree have the underlying class `η` of the Hopf map: `M(2) = η`.
-/

open CategoryTheory Limits Topology OnePoint Set SymmetricSpectrum

namespace ComplementaryLemmas.EquivariantStems

open BasedMap

lemma toStem_of_id {u : stableStem 0}
    (hu : IsStableClass (.refl (Fin 2 → ℝ)) (.refl _) (.id _) u) :
    toStem 0 u = Stem.one false rfl := by
  obtain ⟨-, -, h, h'⟩ := isStableClass_iff.1 hu
  refine h'.trans (Stem.mk_congr ?_)
  rw [← act_self (lead 2)]
  exact congrArg _ (BasedMap.ext fun a => inCoordinates_refl _ a)

/-- The Hopf map as a based `C₂`-map `S^{1+2σ} → S^{1+σ}`. -/
noncomputable def hopfData : C2SphereMap := ⟨1, 2, 1, 1, signHopfMap, isEquivariant_signHopfMap⟩

lemma isStable_hopf : IsStableMap true (0, 1) (sphereMap signHopfMap) := isStable_data hopfData

lemma isStableClass_eta : IsStableClass (hopfDomainHomeomorph 1 Complex.coordHomeomorph)
    Complex.coordHomeomorph Complex.hopfMap stableStem.eta := by
  refine ⟨0, rfl, rfl, rfl, ?_⟩
  rw [piCongrLeft_refl, piCongrLeft_refl]
  rfl

/-- The underlying class of the Hopf map, as an equivariant map, is `η` up to sign. -/
lemma exists_isStableClass_hopf : ∃ x : stableStem 1, IsStableClass (Fin.appendHomeomorph 1 2).symm
    (Fin.appendHomeomorph 1 1).symm signHopfMap x ∧ (x = stableStem.eta ∨ x = -stableStem.eta) := by
  obtain ⟨x, hx⟩ : ∃ x : stableStem 1,
      IsStableClass ((Fin.appendHomeomorph 1 2).symm.trans hopfSource)
        ((Fin.appendHomeomorph 1 1).symm.trans hopfTarget) Complex.hopfMap x :=
    ⟨_, 0, rfl, rfl, rfl, rfl⟩
  refine ⟨x, ?_, eq_or_eq_neg_of_isStableClass hx isStableClass_eta⟩
  have h : inCoordinates (Fin.appendHomeomorph 1 2).symm (Fin.appendHomeomorph 1 1).symm
      signHopfMap = inCoordinates ((Fin.appendHomeomorph 1 2).symm.trans hopfSource)
        ((Fin.appendHomeomorph 1 1).symm.trans hopfTarget) Complex.hopfMap := by
    refine BasedMap.ext fun a => ?_
    change (Fin.appendHomeomorph 1 1).onePointCongr (hopfTarget.symm.onePointCongr
      (Complex.hopfMap (hopfSource ((Fin.appendHomeomorph 1 2).symm a)))) =
        ((Fin.appendHomeomorph 1 1).symm.trans hopfTarget).symm.onePointCongr
          (Complex.hopfMap (hopfSource ((Fin.appendHomeomorph 1 2).symm a)))
    generalize Complex.hopfMap (hopfSource ((Fin.appendHomeomorph 1 2).symm a)) = z
    induction z using OnePoint.rec <;> rfl
  obtain ⟨h1, -, h2⟩ := isStableClass_iff.1 hx
  refine isStableClass_iff.2 ⟨h1, rfl, ?_⟩
  rwa [h]

/-- The class of the Hopf map in degree `σ`. -/
noncomputable def hopfStem : Stem true (0, 1) := Stem.mk _ isStable_hopf

lemma fixed_hopfStem : hopfStem.fixed = Stem.one false rfl + Stem.one false rfl := by
  have h := isStable_fixed (g := false) isStable_hopf
  rw [fixed_signHopfMap] at h
  exact (Stem.mk_congr fixed_signHopfMap).trans (Stem.one_add_one h).symm

lemma trivialize_hopfStem {x : stableStem 1} (hx : IsStableClass (Fin.appendHomeomorph 1 2).symm
    (Fin.appendHomeomorph 1 1).symm signHopfMap x) :
    toStem 1 x = trivialize (zero_add 1) hopfStem.forget ∨
      toStem 1 x = -trivialize (zero_add 1) hopfStem.forget :=
  toStem_eq_or_eq_neg hx (by norm_num) (zero_add 1) isStable_hopf.forget

lemma trivialize_add {a b k : ℤ} (h : a + b = k) (x y : Stem false (a, b)) :
    trivialize h (x + y) = trivialize h x + trivialize h y :=
  Stem.add_comp _ x y _

lemma trivialize_hopfStem_add :
    trivialize (zero_add 1) hopfStem.forget + trivialize (zero_add 1) hopfStem.forget = 0 := by
  rw [← trivialize_add, Stem.forget_add_forget odd_one]
  exact Stem.zero_comp _ _

lemma neg_trivialize_hopfStem :
    -trivialize (zero_add 1) hopfStem.forget = trivialize (zero_add 1) hopfStem.forget :=
  neg_eq_iff_add_eq_zero.2 trivialize_hopfStem_add

lemma toStem_of_isStableClass_hopf {x : stableStem 1} (hx : IsStableClass
    (Fin.appendHomeomorph 1 2).symm (Fin.appendHomeomorph 1 1).symm signHopfMap x) :
    toStem 1 x = trivialize (zero_add 1) hopfStem.forget :=
  (trivialize_hopfStem hx).elim id fun h => h.trans neg_trivialize_hopfStem

/-- The underlying class of the Hopf map is `η`. -/
lemma toStem_eta : toStem 1 stableStem.eta = trivialize (zero_add 1) hopfStem.forget := by
  obtain ⟨x, hx, h⟩ := exists_isStableClass_hopf
  have h1 := toStem_of_isStableClass_hopf hx
  rcases h with rfl | rfl
  · exact h1
  · rw [map_neg, neg_eq_iff_eq_neg] at h1
    exact h1.trans neg_trivialize_hopfStem

lemma isStableClass_hopf : IsStableClass (Fin.appendHomeomorph 1 2).symm
    (Fin.appendHomeomorph 1 1).symm signHopfMap stableStem.eta := by
  obtain ⟨x, hx, -⟩ := exists_isStableClass_hopf
  exact toStem_injective 1 ((toStem_of_isStableClass_hopf hx).trans toStem_eta.symm) ▸ hx

lemma forget_hopfStem_ne_zero : hopfStem.forget ≠ 0 := fun h => by
  refine EtaEssential.eta_ne_zero (toStem_injective 1 (toStem_eta.trans ?_))
  rw [h, map_zero]
  exact Stem.zero_comp _ _

/-- A based `C₂`-map of degree `σ` with the underlying class of the Hopf map has the stable class
`η`. -/
lemma eq_eta {p q m n : ℕ} {f : C(SignSphere p q, SignSphere m n)} {k : ℤ} {x : stableStem k}
    (h : IsStableClass (Fin.appendHomeomorph p q).symm (Fin.appendHomeomorph m n).symm f x)
    (hp : p = m) (hq : q = n + 1) (hf : IsStableMap true (0, 1) (sphereMap f))
    (e : (Stem.mk _ hf).forget = hopfStem.forget) :
    (⟨k, x⟩ : Σ k : ℤ, stableStem k) = ⟨1, stableStem.eta⟩ := by
  obtain ⟨⟨j, h1, h2⟩, -⟩ := isStableClass_iff.1 h
  obtain rfl : k = 1 := by omega
  refine congrArg (Sigma.mk 1) (toStem_injective 1 ?_)
  have h3 := toStem_eq_or_eq_neg h (by exact_mod_cast hq) (zero_add 1) hf.forget
  rw [← Stem.forget_mk hf, e, neg_trivialize_hopfStem, or_self] at h3
  exact h3.trans toStem_eta.symm

/-- A class of degree `k σ` with `k > 1` does not have the geometric fixed points of the Hopf
map. -/
lemma sub_le_one {g : C2SphereMap} (hp : (g.p : ℤ) = g.m + 0)
    (h : Stem.mk _ (isStable_fixed_data g hp) = hopfStem.fixed) : (g.q : ℤ) - g.n ≤ 1 := by
  by_contra h1
  have h2 : IsStableMap true (0, (g.q : ℤ) - g.n) (sphereMap g.map) := by
    have := isStable_data g
    rwa [sub_eq_of_eq_add' hp] at this
  exact forget_hopfStem_ne_zero (Stem.forget_eq_zero_of_fixed (x := Stem.mk _ h2) (not_le.1 h1) h)

lemma exists_toStem_eq (γ : C2Stem) : ∃ f : C2SphereMap, f.toStem = γ := by
  obtain ⟨⟨_, f, rfl⟩⟩ := γ
  exact ⟨f, rfl⟩

variable {u : stableStem 0}

lemma toStem_add_self (hu : IsStableClass (.refl (Fin 2 → ℝ)) (.refl _) (.id _) u) :
    toStem 0 (u + u) = hopfStem.fixed := by
  rw [map_add, toStem_of_id hu]
  exact fixed_hopfStem.symm

lemma eulerClass_ne (γ : C2Stem) : hopfData.toStem * C2SphereMap.eulerClass.toStem ^ 1 ≠
    γ * C2SphereMap.eulerClass.toStem ^ (1 + 1) := fun hγ => by
  obtain ⟨g, rfl⟩ := exists_toStem_eq γ
  obtain ⟨f, hf⟩ := exists_toStem_eq (hopfData.toStem * C2SphereMap.eulerClass.toStem ^ 1)
  obtain ⟨h1, h2, -⟩ := htp_of_eq_mul_pow hf
  obtain ⟨h3, h4, -⟩ := htp_of_eq_mul_pow (hf.trans hγ)
  have h6 : (hopfData.p : ℤ) - hopfData.m = 0 := rfl
  have h7 : (hopfData.q : ℤ) - hopfData.n = 1 := rfl
  have h8 : (f.p : ℤ) = f.m + 0 := by omega
  have h9 := (htp_fixed (hf.trans hγ) h8).symm.trans (htp_fixed hf h8)
  have h5 := sub_le_one (g := g) (by omega) (Stem.mk_eq_iff.2 h9)
  omega

/-- The class of the Hopf map is an equivariant Mahowald invariant of a class of degree zero with
geometric fixed points two. -/
theorem exists_hopfData_mem (hu : IsStableClass (.refl (Fin 2 → ℝ)) (.refl _) (.id _) u) :
    ∃ f : C2SphereMap, f.q = f.n ∧ IsStableClass (.refl _) (.refl _) f.fixedPoints (u + u) ∧
      hopfData.toStem ∈ Monoid.mahowaldInvariant C2SphereMap.eulerClass.toStem f.toStem :=
  exists_mem_mahowaldInvariant (g := hopfData) (k := 1) rfl rfl (toStem_add_self hu) eulerClass_ne

lemma exists_mk_fixed_eq (hu : IsStableClass (.refl (Fin 2 → ℝ)) (.refl _) (.id _) u)
    {f g : C2SphereMap} (hq : f.q = f.n)
    (hf : IsStableClass (.refl _) (.refl _) f.fixedPoints (u + u))
    (h : g.toStem ∈ Monoid.mahowaldInvariant C2SphereMap.eulerClass.toStem f.toStem) :
    ∃ hp : (g.p : ℤ) = g.m + 0, Stem.mk _ (isStable_fixed_data g hp) = hopfStem.fixed := by
  obtain ⟨-, hp, h1⟩ := toStem_eq_fixed hq hf h
  exact ⟨hp, h1.symm.trans (toStem_add_self hu)⟩

/-- The equivariant Mahowald invariants of the classes of degree zero with geometric fixed points
two have degree at most `σ`. -/
theorem sub_le_one_of_mem (hu : IsStableClass (.refl (Fin 2 → ℝ)) (.refl _) (.id _) u)
    {f g : C2SphereMap} (hq : f.q = f.n)
    (hf : IsStableClass (.refl _) (.refl _) f.fixedPoints (u + u))
    (h : g.toStem ∈ Monoid.mahowaldInvariant C2SphereMap.eulerClass.toStem f.toStem) :
    (g.q - g.n : ℤ) ≤ 1 := by
  obtain ⟨hp, h1⟩ := exists_mk_fixed_eq hu hq hf h
  exact sub_le_one hp h1

/-- The equivariant Mahowald invariants of degree `σ` of the classes of degree zero with geometric
fixed points two have the underlying class `η`. -/
theorem eq_eta_of_mem (hu : IsStableClass (.refl (Fin 2 → ℝ)) (.refl _) (.id _) u)
    {f g : C2SphereMap} (hq : f.q = f.n)
    (hf : IsStableClass (.refl _) (.refl _) f.fixedPoints (u + u))
    (h : g.toStem ∈ Monoid.mahowaldInvariant C2SphereMap.eulerClass.toStem f.toStem)
    (hg : 1 ≤ (g.q - g.n : ℤ)) {k : ℤ} {x : stableStem k} (hx : IsStableClass
      (Fin.appendHomeomorph g.p g.q).symm (Fin.appendHomeomorph g.m g.n).symm g.map x) :
    (⟨k, x⟩ : Σ k : ℤ, stableStem k) = ⟨1, stableStem.eta⟩ := by
  obtain ⟨hp, h1⟩ := exists_mk_fixed_eq hu hq hf h
  have h2 := hg.antisymm' (sub_le_one hp h1)
  have h3 : IsStableMap true (0, 1) (sphereMap g.map) := by
    have := isStable_data g
    rwa [sub_eq_of_eq_add' hp, h2] at this
  exact eq_eta hx (by omega) (by omega) h3 (Stem.forget_congr h1)

lemma Stem.exists_mk_eq {g : Bool} {d e : ℤ × ℤ} {F : BasedMap Coordinates Coordinates}
    {hF : IsStableMap g d F} {x : Stem g e}
    (h : (⟨d, Stem.mk F hF⟩ : GradedMonoid (Stem g)) = ⟨e, x⟩) :
    ∃ h : IsStableMap g e F, Stem.mk F h = x := by
  cases h
  exact ⟨hF, rfl⟩

/-- Twice the identity is its own equivariant Mahowald invariant, as it is not divisible by the
Euler class. -/
theorem exists_double_mem (hu : IsStableClass (.refl (Fin 2 → ℝ)) (.refl _) (.id _) u) :
    ∃ g : C2SphereMap, g.q = g.n ∧ ∃ f : C2SphereMap, f.q = f.n ∧
      IsStableClass (.refl _) (.refl _) f.fixedPoints (u + u) ∧
        g.toStem ∈ Monoid.mahowaldInvariant C2SphereMap.eulerClass.toStem f.toStem := by
  obtain ⟨g, -, -, h⟩ := exists_c2SphereMap (Stem.one true (d := (0, 0)) rfl + Stem.one true rfl) 0
  have h0 := (stemMulEquiv_toStem g).symm.trans h
  have hd : (((g.p : ℤ) - g.m, (g.q : ℤ) - g.n) : ℤ × ℤ) = (0, 0) := congrArg Sigma.fst h0
  have hp : (g.p : ℤ) = g.m + 0 := sub_eq_iff_eq_add'.1 (congrArg Prod.fst hd)
  have hq : (g.q : ℤ) = g.n + 0 := sub_eq_iff_eq_add'.1 (congrArg Prod.snd hd)
  obtain ⟨hg, h1⟩ := Stem.exists_mk_eq h0
  refine ⟨g, by omega, exists_mem_mahowaldInvariant (k := 0) hp (by omega) ?_ fun γ hγ => ?_⟩
  · rw [map_add, toStem_of_id hu]
    exact ((congrArg Stem.fixed h1).trans (Stem.fixed_add _ _)).symm
  · obtain ⟨g', rfl⟩ := exists_toStem_eq γ
    rw [pow_zero, mul_one] at hγ
    obtain ⟨h3, h4, h5⟩ := htp_of_eq_mul_pow hγ
    have h6 : IsStableMap true (0, 1) (sphereMap g'.map) := by
      have := isStable_data g'
      rwa [← h3, show (g'.q - g'.n : ℤ) = 1 by omega, sub_eq_of_eq_add' hp] at this
    have h7 : Stem.mk _ hg = Stem.comp (by simp) (Stem.mk _ h6) Stem.euler := Stem.mk_eq_iff.2 (by
      rwa [hd, zero_add, pow_one] at h5)
    have h8 := congrArg Stem.forget (h1.symm.trans h7)
    rw [Stem.forget_comp, Stem.forget_euler, Stem.comp_zero, Stem.forget_add] at h8
    exact Stem.one_ne_zero (Stem.eq_zero_of_zsmul two_ne_zero _ ((two_zsmul _).trans h8))

end ComplementaryLemmas.EquivariantStems
