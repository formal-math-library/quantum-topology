import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.ContentUnit
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Generators
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Twist.Fibre

/-!
# Polynomials off whose zeros a combination of sections is locally good

A polynomial in the coefficients of one of the families is good for it when, wherever it is
invertible, the map of the combination is, locally on the base, bijective along one of the fibres.
There is one whose coefficients generate the unit ideal, also after killing the variables outside a
spanning subfamily, and goodness passes to subfamilies and changes of base.

## Main statements

* `DetCohomology.Weil.Twisted.Generators.exists_isGood₀`,
  `DetCohomology.Weil.Twisted.Generators.exists_isGood₁`,
  `DetCohomology.Weil.Twisted.Generators.comb_extend`.
-/

open MvPolynomial TensorProduct

universe u

namespace DetCohomology.Weil

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R : Type u} [CommRing R] {P : Type u} [CommRing P] [Algebra R P] {r : ℕ}
  {Q : Charts R P} {E : Bundle Q r} {L M : Twisted E}

section LocallyGood

variable {S : Type u} [CommRing S] [Algebra R S] {P' : Type u} [CommRing P'] [Algebra S P']
  [Algebra R P'] [IsScalarTower R S P'] {Q' : Charts S P'} {h : Q.Hom S Q'} {E' : Bundle Q' r}
  {g : Bundle.Hom h E E'} {L' M' : Twisted E'}

/-- A change of base of a map that is locally bijective along a fibre is so too. -/
theorem Map.LocallyGood.comm {f : Map L M} {f' : Map L' M'} (hf : f.LocallyGood)
    {m : Twisted.Hom g L L'} {m₂ : Twisted.Hom g M M'} (hc : Map.Comm m m₂ f f') :
    f'.LocallyGood := by
  intro 𝔮 h𝔮
  obtain ⟨a, ha, hgood⟩ := hf (𝔮.comap (algebraMap R S)) (Ideal.comap_isPrime _ _)
  refine ⟨algebraMap R S a, ha, ?_⟩
  let T := Localization.Away (algebraMap R S a)
  have hu : IsUnit (algebraMap R T a) := by
    rw [IsScalarTower.algebraMap_apply R S T]
    exact IsLocalization.Away.algebraMap_isUnit _
  let := (IsLocalization.Away.lift a (g := algebraMap R T) hu : Localization.Away a →+* T).toAlgebra
  have : IsScalarTower R (Localization.Away a) T := IsScalarTower.of_algebraMap_eq fun x ↦
    (IsLocalization.Away.lift_eq a hu x).symm
  have hc' := (f.comm_baseChange (Localization.Away a)).factor (hc.comp (f'.comm_baseChange T))
  exact hgood.imp hc'.good₀ hc'.good₁

end LocallyGood

/-- Evaluation of a polynomial with other variables killed. -/
theorem aeval_killCompl {σ τ S : Type*} [CommRing S] [Algebra R S] {e : σ → τ}
    (he : Function.Injective e) (x : σ → S) (a : MvPolynomial τ R) :
    aeval x (killCompl he a) = aeval (Function.extend e x 0) a := by
  refine AlgHom.congr_fun (φ₁ := (aeval x).comp (killCompl he)) ?_ a
  refine algHom_ext fun i ↦ ?_
  rw [AlgHom.comp_apply, aeval_X, killCompl, aeval_X]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [aeval_X, he.extend_apply, Equiv.ofInjective_symm_apply]
  · rw [map_zero, Function.extend_apply' _ _ _ h, Pi.zero_apply]

namespace Twisted.Generators

variable (G : M.Generators)

/-- Where the polynomial in the coefficients of the first family is invertible the map is locally
good. -/
def IsGood₀ (a : MvPolynomial (Fin G.n₀) R) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra R S] (P' : Type u) [CommRing P'] [Algebra S P']
    [Algebra R P'] [IsScalarTower R S P'] (Q' : Charts S P') (h : Q.Hom S Q') (E' : Bundle Q' r)
    (g : Bundle.Hom h E E') (M' : Twisted E') (m : Twisted.Hom g M M') (L' : Twisted E')
    (x : Fin G.n₀ ⊕ Fin G.n₁ → S), IsUnit (aeval (x ∘ Sum.inl) a) → (G.map m L' x).LocallyGood

/-- Where the polynomial in the coefficients of the second family is invertible the map is locally
good. -/
def IsGood₁ (b : MvPolynomial (Fin G.n₁) R) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra R S] (P' : Type u) [CommRing P'] [Algebra S P']
    [Algebra R P'] [IsScalarTower R S P'] (Q' : Charts S P') (h : Q.Hom S Q') (E' : Bundle Q' r)
    (g : Bundle.Hom h E E') (M' : Twisted E') (m : Twisted.Hom g M M') (L' : Twisted E')
    (x : Fin G.n₀ ⊕ Fin G.n₁ → S), IsUnit (aeval (x ∘ Sum.inr) b) → (G.map m L' x).LocallyGood

/-- The combination of a subfamily with given scalars is that of the families with the scalars
extended by zero. -/
theorem comb_extend (G' : M.Generators) {e₀ : Fin G.n₀ → Fin G'.n₀} {e₁ : Fin G.n₁ → Fin G'.n₁}
    (he₀ : Function.Injective e₀) (he₁ : Function.Injective e₁) (hv : ∀ i, G'.v (e₀ i) = G.v i)
    (hw : ∀ j, G'.w (e₁ j) = G.w j) {S : Type u} [CommRing S] [Algebra R S] {P' : Type u}
    [CommRing P'] [Algebra S P'] [Algebra R P'] [IsScalarTower R S P'] {Q' : Charts S P'}
    {h : Q.Hom S Q'} {E' : Bundle Q' r} {g : Bundle.Hom h E E'} {M' : Twisted E'}
    (m : Twisted.Hom g M M') (x : Fin G.n₀ ⊕ Fin G.n₁ → S) :
    G'.comb m (Sum.elim (Function.extend e₀ (x ∘ Sum.inl) 0)
      (Function.extend e₁ (x ∘ Sum.inr) 0)) = G.comb m x := by
  refine congrArg₂ (· + ·) ?_ ?_
  · refine (Fintype.sum_of_injective e₀ he₀ _ _ (fun k hk ↦ ?_) fun i ↦ ?_).symm
    · rw [Sum.elim_inl, Function.extend_apply' _ _ _ hk, Pi.zero_apply, zero_smul]
    · rw [Sum.elim_inl, he₀.extend_apply, hv]
      rfl
  · refine (Fintype.sum_of_injective e₁ he₁ _ _ (fun k hk ↦ ?_) fun i ↦ ?_).symm
    · rw [Sum.elim_inr, Function.extend_apply' _ _ _ hk, Pi.zero_apply, zero_smul]
    · rw [Sum.elim_inr, he₁.extend_apply, hw]
      rfl

variable {G} in
/-- Goodness passes to subfamilies. -/
theorem IsGood₀.killCompl {G' : M.Generators} {a : MvPolynomial (Fin G'.n₀) R} (ha : G'.IsGood₀ a)
    {e₀ : Fin G.n₀ → Fin G'.n₀} {e₁ : Fin G.n₁ → Fin G'.n₁} (he₀ : Function.Injective e₀)
    (he₁ : Function.Injective e₁) (hv : ∀ i, G'.v (e₀ i) = G.v i)
    (hw : ∀ j, G'.w (e₁ j) = G.w j) : G.IsGood₀ (MvPolynomial.killCompl he₀ a) := by
  intro S _ _ P' _ _ _ _ Q' h E' g M' m L' x hu
  rw [aeval_killCompl he₀] at hu
  have := ha S P' Q' h E' g M' m L' (Sum.elim (Function.extend e₀ (x ∘ Sum.inl) 0)
    (Function.extend e₁ (x ∘ Sum.inr) 0)) hu
  unfold Generators.map at this ⊢
  simpa only [G.comb_extend G' he₀ he₁ hv hw m x] using this

/-- When a subfamily spans along the zeros, some good polynomial has coefficients generating the
unit ideal after killing the other variables. -/
theorem exists_isGood₀ {k : ℕ} {e : Fin k → Fin G.n₀} (he : Function.Injective e)
    (hgen : ∀ y ∈ M.Y₀, ∃ c : Fin k → R, ∃ z ∈ M.Y₀,
      y = ∑ i, c i • G.v (e i) + (Q.t : P) • z) :
    ∃ a, G.IsGood₀ a ∧ Ideal.span (Set.range (MvPolynomial.killCompl he a).coeff) = ⊤ := by
  obtain ⟨n, g, hg, hloc⟩ := M.cover₀.exists_norm_family he G.v G.v_mem₀ hgen
  obtain ⟨c, hc⟩ := exists_sum_span_coeff_eq_top (fun l ↦ MvPolynomial.killCompl he (g l)) (by
    by_contra hne
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨l, d, hd⟩ := hg 𝔪 h𝔪.isPrime
    exact hd (hle (Ideal.subset_span ⟨(l, d), rfl⟩)))
  refine ⟨∑ l, rename e (c l) * g l, ?_,
    by simpa only [map_sum, map_mul, killCompl_rename_app] using hc⟩
  intro S _ _ P' _ _ _ _ Q' h E' g' M' m L' x hu 𝔮 h𝔮
  obtain ⟨l, hl⟩ : ∃ l, aeval (x ∘ Sum.inl) (g l) ∉ 𝔮 := by
    by_contra! hall
    refine h𝔮.ne_top (Ideal.eq_top_of_isUnit_mem _ ?_ hu)
    rw [map_sum]
    exact Ideal.sum_mem _ fun l _ ↦ by rw [map_mul]; exact 𝔮.mul_mem_left _ (hall l)
  refine ⟨_, hl, Or.inl ?_⟩
  let T := Localization.Away (aeval (x ∘ Sum.inl) (g l))
  let mT := m.comp (M'.baseChangeHom T)
  have hc := (G.comm_map m L' (L'.baseChange T) mT x).factor ((G.map m L' x).comm_baseChange T)
  refine hc.good₀ (G.good₀_map mT _ _ fun y hy ↦ ?_)
  have hu' : IsUnit (aeval ((fun s ↦ algebraMap S T (x s)) ∘ Sum.inl) (g l)) := by
    rw [show (fun s ↦ algebraMap S T (x s)) ∘ Sum.inl = algebraMap S T ∘ (x ∘ Sum.inl) from rfl,
      aeval_algebraMap_apply]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨p, hp, z, hz, hy'⟩ := hloc T (T ⊗[S] P') _ _ _ _ mT.mapY
    (h.comp (Q'.baseChangeHom T)).zero mT.zero _ l hu' y hy
  exact ⟨⟨p, hp⟩, z, hz, by rw [hy', (h.comp (Q'.baseChangeHom T)).map_t]; rfl⟩

/-- When a subfamily spans along the poles, some good polynomial has coefficients generating the
unit ideal after killing the other variables. -/
theorem exists_isGood₁ {k : ℕ} {e : Fin k → Fin G.n₁} (he : Function.Injective e)
    (hgen : ∀ y ∈ M.Y₁, ∃ c : Fin k → R, ∃ z ∈ M.Y₁,
      y = ∑ i, c i • G.w (e i) + ((Q.t⁻¹ : Pˣ) : P) • z) :
    ∃ b, G.IsGood₁ b ∧ Ideal.span (Set.range (MvPolynomial.killCompl he b).coeff) = ⊤ := by
  obtain ⟨n, g, hg, hloc⟩ := M.cover₁.exists_norm_family he G.w G.w_mem₁ hgen
  obtain ⟨c, hc⟩ := exists_sum_span_coeff_eq_top (fun l ↦ MvPolynomial.killCompl he (g l)) (by
    by_contra hne
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨l, d, hd⟩ := hg 𝔪 h𝔪.isPrime
    exact hd (hle (Ideal.subset_span ⟨(l, d), rfl⟩)))
  refine ⟨∑ l, rename e (c l) * g l, ?_,
    by simpa only [map_sum, map_mul, killCompl_rename_app] using hc⟩
  intro S _ _ P' _ _ _ _ Q' h E' g' M' m L' x hu 𝔮 h𝔮
  obtain ⟨l, hl⟩ : ∃ l, aeval (x ∘ Sum.inr) (g l) ∉ 𝔮 := by
    by_contra! hall
    refine h𝔮.ne_top (Ideal.eq_top_of_isUnit_mem _ ?_ hu)
    rw [map_sum]
    exact Ideal.sum_mem _ fun l _ ↦ by rw [map_mul]; exact 𝔮.mul_mem_left _ (hall l)
  refine ⟨_, hl, Or.inr ?_⟩
  let T := Localization.Away (aeval (x ∘ Sum.inr) (g l))
  let mT := m.comp (M'.baseChangeHom T)
  have hc := (G.comm_map m L' (L'.baseChange T) mT x).factor ((G.map m L' x).comm_baseChange T)
  refine hc.good₁ (G.good₁_map mT _ _ fun y hy ↦ ?_)
  have hu' : IsUnit (aeval ((fun s ↦ algebraMap S T (x s)) ∘ Sum.inr) (g l)) := by
    rw [show (fun s ↦ algebraMap S T (x s)) ∘ Sum.inr = algebraMap S T ∘ (x ∘ Sum.inr) from rfl,
      aeval_algebraMap_apply]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨p, hp, z, hz, hy'⟩ := hloc T (T ⊗[S] P') _ _ _ _ mT.mapY
    (h.comp (Q'.baseChangeHom T)).infty mT.infty _ l hu' y hy
  exact ⟨⟨p, hp⟩, z, hz, by rw [hy', (h.comp (Q'.baseChangeHom T)).map_t_inv]; rfl⟩

section BaseChange

variable {S : Type u} [CommRing S] [Algebra R S] {P' : Type u} [CommRing P'] [Algebra S P']
  [Algebra R P'] [IsScalarTower R S P'] {Q' : Charts S P'} {h : Q.Hom S Q'} {E' : Bundle Q' r}
  {g : Bundle.Hom h E E'} {M' : Twisted E'} (m : Twisted.Hom g M M')

variable {G} in
/-- Goodness passes to changes of base. -/
theorem IsGood₀.baseChange {a : MvPolynomial (Fin G.n₀) R} (ha : G.IsGood₀ a) :
    (G.baseChange m).IsGood₀ (MvPolynomial.map (algebraMap R S) a) := by
  intro T _ _ P'' _ _ _ _ Q'' h'' E'' g'' M'' m'' L'' x hu
  let := ((algebraMap S T).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let := ((algebraMap T P'').comp (algebraMap R T)).toAlgebra
  have : IsScalarTower R T P'' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R S P'' := IsScalarTower.of_algebraMap_eq fun c ↦ by
    show algebraMap T P'' (algebraMap S T (algebraMap R S c)) = _
    rw [← IsScalarTower.algebraMap_apply]
  replace hu : IsUnit (aeval (x ∘ Sum.inl : Fin G.n₀ → T) a) :=
    (congrArg IsUnit (aeval_map_algebraMap (B := T) S (x ∘ Sum.inl : Fin G.n₀ → T) a)).mp hu
  exact ha T P'' Q'' (h.comp h'') E'' (g.comp g'') M'' (m.comp m'') L'' x hu

end BaseChange

end Twisted.Generators

end DetCohomology.Weil
