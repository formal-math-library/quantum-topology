/-
Coherent sheaves as quotients of locally free ones.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ChartDivisor
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentDerived.CoherentSubsheaf

/-!
# Coherent sheaves as quotients of sums of ideal sheaves

Let every open lie in a chart that is the complement of a divisor.  The powers of the functions
that cut out the chart generate invertible ideal sheaves, and a section of a coherent sheaf over the
chart times a high power extends to a morphism from one of them.  So every coherent sheaf is a
quotient of a finite sum of such ideal sheaves, which is coherent and flat on every open.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.exists_extended_sections`
* `AlgebraicGeometry.GradedRingDiagram.exists_cover`
* `AlgebraicGeometry.GradedRingDiagram.exists_flat_cover`
-/

open CategoryTheory Limits LaurentPolynomial LaurentCoaction DirectSum ZeroObject FurtherTheory

open scoped nonZeroDivisors

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} {M : X.Modules}

/-- A power of a homogeneous function is homogeneous. -/
theorem pow_mem_piece {U : P} {a : X.ring U} {i : ℤ} (ha : a ∈ X.piece U i) (n : ℕ) :
    a ^ n ∈ X.piece U (n * i) := by
  induction n with
  | zero => simpa using one_mem_piece (X := X) U
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_piece ih ha

variable {v : P} (D : ChartDivisor X v)

/-- **Extension of a section.**  A section over the chart `v`, times a high power of the
functions cutting out that chart, extends to all opens compatibly. -/
theorem exists_extended_sections [HasIntersections P] [Finite P] (hM : IsCoherent M) (e : ℤ)
    (x : M.obj.obj (⟨v, e⟩ : X.Site)) :
    ∃ (k : ℕ) (y : ∀ U, M.obj.obj (⟨U, e + k * D.wt U⟩ : X.Site)),
      (∀ U, totRes M (le_inter_left U v) (totOf M U _ (y U)) =
        X.res (le_inter_left U v) (D.fn U) ^ k •
          totRes M (le_inter_right U v) (totOf M _ e x)) ∧
      ∀ (U V : P) (h : U ≤ V) (u : X.ring V), X.res h (D.fn U) = u * D.fn V →
        totRes M h (totOf M U _ (y U)) = u ^ k • totOf M V _ (y V) := by
  classical
  cases nonempty_fintype P
  have hM U : Localizes M (le_inter_left U v) (D.fn U) :=
    localizes_of_isCoherent hM _ _ (D.isLocalization _ (isLUB_inter U v))
  let x' (U) : Tot M (inter U v) := totRes M (le_inter_right U v) (totOf M _ e x)
  have hlift (U) : ∃ (n : ℕ) (z : M.obj.obj (⟨U, e + n * D.wt U⟩ : X.Site)),
      totRes M (le_inter_left U v) (totOf M U _ z) =
        X.res (le_inter_left U v) (D.fn U) ^ n • x' U := by
    obtain ⟨n, z, hz⟩ := (hM U).exists_totRes_eq (x' U)
    refine ⟨n, z (e + n * D.wt U), ?_⟩
    have hmem : X.res (le_inter_left U v) (D.fn U) ^ n ∈ X.piece (inter U v) (n * D.wt U) :=
      pow_mem_piece (res_mem_piece _ (D.fn_mem U)) n
    let a : (⟨v, e⟩ : X.Site) ⟶ ⟨inter U v, e + n * D.wt U⟩ :=
      Site.homMk (le_inter_right U v)
        (show _ ∈ X.piece (inter U v) (e + n * D.wt U - e) by
          rw [add_sub_cancel_left]; exact hmem)
    have ha : X.res (le_inter_left U v) (D.fn U) ^ n • x' U = totOf M _ _ (M.obj.map a x) :=
      smul_totRes_totOf (le_inter_right U v) a x
    rw [ha] at hz ⊢
    -- both sides have one weight, so one may keep the component of that weight
    refine DFinsupp.ext fun d => ?_
    rw [totRes_apply]
    by_cases hd : e + n * D.wt U = d
    · subst hd
      rw [show (totOf M U (e + n * D.wt U) (z (e + n * D.wt U))) (e + n * D.wt U) =
          z (e + n * D.wt U) from DirectSum.lof_apply ℂ _ _, ← totRes_apply, hz]
    · rw [show (totOf M U (e + n * D.wt U) (z (e + n * D.wt U))) d = 0 from
          DirectSum.of_eq_of_ne _ _ _ (Ne.symm hd), map_zero,
        show (totOf M (inter U v) (e + n * D.wt U) (M.obj.map a x)) d = 0 from
          DirectSum.of_eq_of_ne _ _ _ (Ne.symm hd)]
  choose n z hz using hlift
  let k₀ := Finset.univ.sup n
  have hpush {U} (k l : ℕ) (s : M.obj.obj (⟨U, e + k * D.wt U⟩ : X.Site)) :
      ∃ s' : M.obj.obj (⟨U, e + (l + k : ℕ) * D.wt U⟩ : X.Site),
        totOf M U _ s' = D.fn U ^ l • totOf M U _ s :=
    ⟨_, (smul_totOf (i := (l : ℤ) * D.wt U) (e := e + (l + k : ℕ) * D.wt U) (by push_cast; ring)
      (pow_mem_piece (D.fn_mem U) l) s).symm⟩
  have hk₀ (U) : ∃ s : M.obj.obj (⟨U, e + k₀ * D.wt U⟩ : X.Site),
      totRes M (le_inter_left U v) (totOf M U _ s) =
        X.res (le_inter_left U v) (D.fn U) ^ k₀ • x' U := by
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le'
      (show n U ≤ k₀ from Finset.le_sup (Finset.mem_univ U))
    rw [hl]
    obtain ⟨s', hs'⟩ := hpush (n U) l (z U)
    refine ⟨s', ?_⟩
    rw [hs', Localizes.totRes_pow_smul, hz, smul_smul, pow_add]
  choose s hs using hk₀
  -- the failure of compatibility is killed by a power of the function on the smaller open
  have hkill (p : P × P) : ∃ t : ℕ, ∀ h : p.1 ≤ p.2, ∀ u : X.ring p.2,
      X.res h (D.fn p.1) = u * D.fn p.2 → D.fn p.2 ^ t •
        (totRes M h (totOf M p.1 _ (s p.1)) - u ^ k₀ • totOf M p.2 _ (s p.2)) = 0 := by
    obtain ⟨U, V⟩ := p
    by_cases h : U ≤ V
    swap
    · exact ⟨0, fun h' => absurd h' h⟩
    obtain ⟨u₀, -, hu₀⟩ := D.exists_unit h
    have hD : ∀ u : X.ring V, X.res h (D.fn U) = u * D.fn V → totRes M (le_inter_left V v)
        (totRes M h (totOf M U _ (s U)) - u ^ k₀ • totOf M V _ (s V)) = 0 := by
      intro u hu
      have h1 : totRes M (le_inter_left V v) (totRes M h (totOf M U _ (s U))) =
          totRes M (inter_mono h le_rfl) (X.res (le_inter_left U v) (D.fn U) ^ k₀ • x' U) := by
        rw [← hs U, totRes_trans, totRes_trans]
      rw [map_sub, LinearMap.map_smulₛₗ, hs V, h1, LinearMap.map_smulₛₗ,
        show totRes M (inter_mono h le_rfl) (x' U) = x' V from totRes_trans _ _ _, smul_smul,
        sub_eq_zero]
      refine congrArg (· • x' V) ?_
      show X.res (inter_mono h le_rfl) (X.res (le_inter_left U v) (D.fn U) ^ k₀) =
        X.res (le_inter_left V v) (u ^ k₀) * X.res (le_inter_left V v) (D.fn V) ^ k₀
      rw [map_pow, map_pow, ← mul_pow, ← map_mul, ← hu, X.res_trans, X.res_trans]
    -- the same power serves for every `u`
    obtain ⟨t, ht⟩ := (hM V).exists_smul_eq_zero _ (hD u₀ hu₀)
    refine ⟨t + k₀, fun _ u hu => ?_⟩
    have he : D.fn V ^ k₀ * u ^ k₀ = D.fn V ^ k₀ * u₀ ^ k₀ := by
      rw [← mul_pow, ← mul_pow, mul_comm (D.fn V) u, mul_comm (D.fn V) u₀, ← hu, ← hu₀]
    rw [pow_add, mul_smul, smul_sub, smul_smul, he, ← smul_smul, ← smul_sub, smul_comm, ht,
      smul_zero]
  choose t ht using hkill
  let T := Finset.univ.sup t
  choose y hy using fun U => hpush k₀ T (s U)
  refine ⟨T + k₀, y, fun U => ?_, fun U V h u hu => ?_⟩
  · rw [hy, Localizes.totRes_pow_smul, hs, smul_smul, pow_add]
  · rw [hy, hy, LinearMap.map_smulₛₗ, smul_smul, pow_add, ← sub_eq_zero]
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le'
      (show t (U, V) ≤ T from Finset.le_sup (Finset.mem_univ (U, V)))
    have h0 := congrArg ((u ^ T * D.fn V ^ l) • ·) (ht (U, V) h u hu)
    simp only [smul_zero, smul_sub, smul_smul] at h0
    refine Eq.trans ?_ h0
    have e1 : (X.res h).toRingHom (D.fn U ^ T) = u ^ T * D.fn V ^ l * D.fn V ^ t (U, V) := by
      show X.res h (D.fn U ^ T) = _
      rw [map_pow, hu, mul_pow, hl, pow_add]
      ring
    rw [e1, show u ^ T * u ^ k₀ * D.fn V ^ T =
        u ^ T * D.fn V ^ l * (D.fn V ^ t (U, V) * u ^ k₀) by
      rw [hl, pow_add]; ring]

/-- The ideal sheaf of a power of the functions cutting out a chart, with weights moved by `e`. -/
def powerIdeal (k : ℕ) (e : ℤ) : X.Subquotient PUnit :=
  (fun _ => e, ⟨(fun U => Submodule.span (X.ring U) {fun _ => D.fn U ^ k}, fun _ => ⊥),
    fun {U V} h w => ⟨fun hw => by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw
      obtain ⟨u, -, hu⟩ := D.exists_unit h
      refine Submodule.mem_span_singleton.2 ⟨X.res h r * u ^ k, funext fun _ => ?_⟩
      simp [map_mul, map_pow, hu, mul_pow, mul_assoc],
    fun hw => by
      rw [(Submodule.mem_bot _).1 hw]
      exact (Submodule.mem_bot _).2 (funext fun _ => map_zero _)⟩⟩)

/-- These ideal sheaves are coherent. -/
theorem isCoherent_powerIdeal [IsNoetherianFlat X] (k : ℕ) (e : ℤ) :
    IsCoherent (powerIdeal D k e).toModule := by
  refine Subquotient.isCoherent_toModule ⟨fun {U V} h => ?_, fun {U V} h w hw => ?_⟩
  · rw [powerIdeal, Submodule.span_le, Set.singleton_subset_iff]
    obtain ⟨u, hu, he⟩ := D.exists_unit h
    obtain ⟨u', hu'⟩ := hu.exists_left_inv
    rw [show (fun _ : PUnit => D.fn V ^ k) = u' ^ k • (X.res h ∘ fun _ : PUnit => D.fn U ^ k) from
      funext fun _ => by
        show D.fn V ^ k = u' ^ k * X.res h (D.fn U ^ k)
        rw [map_pow, he, mul_pow, ← mul_assoc, ← mul_pow, hu', one_pow, one_mul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, ⟨Submodule.mem_span_singleton_self _, e + k * D.wt U, fun _ => by
        show D.fn U ^ k ∈ X.piece U (e + k * D.wt U - e)
        rw [add_sub_cancel_left]
        exact pow_mem_piece (D.fn_mem U) k⟩, rfl⟩)
  · rw [(Submodule.mem_bot _).1 hw]
    exact zero_mem _

/-- A module is isomorphic to the ideal sheaf of the power `k` if it has free generators which
differ as the powers of the functions do. -/
def IsPowerIdeal (k : ℕ) (e : ℤ) (L : X.Modules) : Prop :=
  ∃ x : ∀ U, L.obj.obj (⟨U, e + k * D.wt U⟩ : X.Site),
    (∀ (U) (A : X.Site), U ≤ A.pos → Function.Bijective
      fun f : (⟨U, e + k * D.wt U⟩ : X.Site) ⟶ A => L.obj.map f (x U)) ∧
    ∀ (U V : P) (h : U ≤ V) (u : X.ring V), X.res h (D.fn U) = u * D.fn V →
      totRes L h (totOf L U _ (x U)) = u ^ k • totOf L V _ (x V)

theorem isPowerIdeal_powerIdeal (k : ℕ) (e : ℤ) :
    IsPowerIdeal D k e (powerIdeal D k e).toModule := by
  classical
  let S := powerIdeal D k e
  have hgk (U) : D.fn U ^ k ∈ X.piece U (e + k * D.wt U - e) := by
    rw [add_sub_cancel_left]
    exact pow_mem_piece (D.fn_mem U) k
  let x (U) : S.toModule.obj.obj (⟨U, e + k * D.wt U⟩ : X.Site) :=
    Submodule.Quotient.mk ⟨fun _ => D.fn U ^ k, Submodule.mem_span_singleton_self _, fun _ => hgk U⟩
  refine ⟨x, fun U A hA => ?_, fun U V h u hu => ?_⟩
  · obtain ⟨u, hu, he⟩ := D.exists_unit hA
    have hr : X.res hA (D.fn U) ^ k ∈ (X.ring A.pos)⁰ := by
      rw [he]
      exact pow_mem (mul_mem hu.mem_nonZeroDivisors (D.fn_regular A.pos)) k
    refine ⟨fun f f' hff => Subtype.ext ?_, fun s => ?_⟩
    · have h0 : Subquotient.act f (fun _ : PUnit => D.fn U ^ k) -
          Subquotient.act f' (fun _ : PUnit => D.fn U ^ k) ∈ S.den A.pos :=
        (Submodule.Quotient.eq (S.weightZero A)).1 hff
      rw [Subquotient.act_of_le f hA, Subquotient.act_of_le f' hA] at h0
      have h1 := congrFun ((Submodule.mem_bot _).1 h0) PUnit.unit
      simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_pow,
        Pi.zero_apply, sub_eq_zero] at h1
      exact mul_cancel_right_mem_nonZeroDivisors hr |>.1 h1
    · obtain ⟨⟨w, hw, hww⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ s
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw
      obtain ⟨u', hu'⟩ := hu.exists_left_inv
      let a : X.ring A.pos := r * u' ^ k
      have ha : a * X.res hA (D.fn U) ^ k = r * D.fn A.pos ^ k := by
        simp only [a, he]
        rw [mul_assoc, ← mul_pow, ← mul_assoc u', hu', one_mul]
      refine ⟨homComponent hA (e + k * D.wt U) A.wt a, ?_⟩
      refine (Submodule.Quotient.eq _).2 ?_
      show Subquotient.act (A := (⟨U, e + k * D.wt U⟩ : X.Site))
          (homComponent hA (e + k * D.wt U) A.wt a) (fun _ : PUnit => D.fn U ^ k) -
        r • (fun _ : PUnit => D.fn A.pos ^ k) ∈ S.den A.pos
      rw [Subquotient.act_of_le _ hA]
      refine (Submodule.mem_bot _).2 (funext fun p => sub_eq_zero.2 ?_)
      show (X.coaction A.pos a).coeff (A.wt - (e + k * D.wt U)) * X.res hA (D.fn U ^ k) =
        r * D.fn A.pos ^ k
      have hp : X.res hA (D.fn U ^ k) ∈ X.piece A.pos (k * D.wt U) :=
        res_mem_piece hA (pow_mem_piece (D.fn_mem U) k)
      have hb : r * D.fn A.pos ^ k ∈ X.piece A.pos (A.wt - e) := hww PUnit.unit
      rw [map_pow] at hp ⊢
      rw [mul_comm, show A.wt - (e + k * D.wt U) = A.wt - e - k * D.wt U by ring,
        ← coeff_coaction_mul hp, mul_comm, ha, (mem_piece _).1 hb, coeff_C_mul_T, if_pos rfl]
  · let a : (⟨U, e + k * D.wt U⟩ : X.Site) ⟶ ⟨V, e + k * D.wt U⟩ :=
      Site.homMk h (show (1 : X.ring V) ∈ _ by rw [sub_self]; exact one_mem_piece V)
    have e1 := smul_totRes_totOf (M := S.toModule) h a (x U)
    rw [show a.1 = 1 from rfl, one_smul] at e1
    refine e1.trans ?_
    refine DFinsupp.ext fun d => ?_
    rw [smul_totOf_apply]
    by_cases hd : e + k * D.wt U = d
    · subst hd
      refine (DirectSum.lof_apply ℂ _ _).trans ?_
      refine (Submodule.Quotient.eq _).2 ?_
      show Subquotient.act (A := (⟨U, e + k * D.wt U⟩ : X.Site)) a (fun _ : PUnit => D.fn U ^ k) -
        Subquotient.act (A := (⟨V, e + k * D.wt V⟩ : X.Site))
          (homComponent le_rfl (e + k * D.wt V) (e + k * D.wt U) (u ^ k))
          (fun _ : PUnit => D.fn V ^ k) ∈ S.den V
      erw [Subquotient.act_of_le (A := (⟨U, e + k * D.wt U⟩ : X.Site)) a h,
        Subquotient.act_of_le (A := (⟨V, e + k * D.wt V⟩ : X.Site))
          (homComponent le_rfl (e + k * D.wt V) (e + k * D.wt U) (u ^ k)) le_rfl]
      refine (Submodule.mem_bot _).2 (funext fun p => sub_eq_zero.2 ?_)
      show 1 * X.res h (D.fn U ^ k) =
        (X.coaction V (u ^ k)).coeff (e + k * D.wt U - (e + k * D.wt V)) * X.res le_rfl (D.fn V ^ k)
      have hp : D.fn V ^ k ∈ X.piece V (k * D.wt V) := pow_mem_piece (D.fn_mem V) k
      have hq : X.res h (D.fn U ^ k) ∈ X.piece V (k * D.wt U) :=
        res_mem_piece h (pow_mem_piece (D.fn_mem U) k)
      rw [X.res_self, one_mul, mul_comm,
        show e + k * D.wt U - (e + k * D.wt V) = k * D.wt U - k * D.wt V by ring,
        ← coeff_coaction_mul hp,
        ← mul_pow, mul_comm, ← hu, ← map_pow, (mem_piece _).1 hq, coeff_C_mul_T, if_pos rfl]
    · refine (DirectSum.of_eq_of_ne _ _ _ (Ne.symm hd)).trans
        ((Submodule.Quotient.mk_eq_zero _).2 ?_).symm
      show Subquotient.act (A := (⟨V, e + k * D.wt V⟩ : X.Site))
        (homComponent le_rfl (e + k * D.wt V) d (u ^ k)) (fun _ : PUnit => D.fn V ^ k) ∈ S.den V
      erw [Subquotient.act_of_le (A := (⟨V, e + k * D.wt V⟩ : X.Site))
        (homComponent le_rfl (e + k * D.wt V) d (u ^ k)) le_rfl]
      refine (Submodule.mem_bot _).2 (funext fun p => ?_)
      show (X.coaction V (u ^ k)).coeff (d - (e + k * D.wt V)) * X.res le_rfl (D.fn V ^ k) = 0
      have hp : D.fn V ^ k ∈ X.piece V (k * D.wt V) := pow_mem_piece (D.fn_mem V) k
      have hq : X.res h (D.fn U ^ k) ∈ X.piece V (k * D.wt U) :=
        res_mem_piece h (pow_mem_piece (D.fn_mem U) k)
      rw [X.res_self, mul_comm, show d - (e + k * D.wt V) = d - e - k * D.wt V by ring,
        ← coeff_coaction_mul hp, ← mul_pow, mul_comm, ← hu, ← map_pow, (mem_piece _).1 hq,
        coeff_C_mul_T, if_neg (by omega)]

/-- A section over the chart lies in the image of a map from one of these ideal sheaves. -/
theorem exists_hom_of_isPowerIdeal [HasIntersections P] [Finite P] (hM : IsCoherent M) (e : ℤ)
    (x : M.obj.obj (⟨v, e⟩ : X.Site)) :
    ∃ k : ℕ, ∀ L, IsPowerIdeal D k e L →
      ∃ φ : L ⟶ M, totOf M v e x ∈ LinearMap.range (totMap v φ) := by
  obtain ⟨k, y, hy₁, hy₂⟩ := exists_extended_sections D hM e x
  refine ⟨k, fun L ⟨gen, hgen, hrel⟩ => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_hom_of_freeGenerators (M := M) (fun U => e + k * D.wt U) gen hgen y
    fun U V h r r' hrr => by
      obtain ⟨u, -, hu⟩ := D.exists_unit h
      rw [hrel U V h u hu, smul_smul] at hrr
      rw [hy₂ U V h u hu, smul_smul]
      exact congrArg (· • totOf M V _ (y V))
        (injective_smul_totOf_of_freeGenerator (gen V) (fun e => hgen V ⟨V, e⟩ le_rfl) hrr)
  have hle : inter v v ≤ v := inter_le le_rfl le_rfl
  obtain ⟨w, hw⟩ : ∃ w, w * D.fn v = 1 := by
    have h1 := @IsLocalization.Away.algebraMap_isUnit _ _ (X.ring v) _
      ((X.res le_rfl).toRingHom.toAlgebra) (D.fn v) (D.isLocalization (le_refl v) (by simp))
    have h2 : IsUnit (X.res (le_refl v) (D.fn v)) := h1
    rw [X.res_self] at h2
    exact h2.exists_left_inv
  refine ⟨φ, w ^ k • totOf _ v _ (gen v), ?_⟩
  have key : totOf M v _ (y v) = D.fn v ^ k • totOf M v e x := by
    have := congrArg (totRes M hle) (hy₁ v)
    rwa [LinearMap.map_smulₛₗ, totRes_trans, totRes_trans, totRes_self, totRes_self,
      show (X.res hle).toRingHom (X.res (le_inter_left v v) (D.fn v) ^ k) = D.fn v ^ k by
        show X.res hle _ = _
        rw [map_pow, X.res_trans, X.res_self]] at this
  rw [map_smul]
  show w ^ k • totMapLin v φ (totOf _ v _ (gen v)) = _
  rw [totMapLin_totOf, hφ, key, smul_smul, ← mul_pow, hw, one_pow, one_smul]

/-- **Covers by ideal sheaves.**  Let every open lie in a chart whose ideal sheaves can be chosen
with a property.  Then every coherent sheaf is a quotient of a finite sum of modules with this
property. -/
theorem exists_cover [HasIntersections P] [Finite P] (R : ObjectProperty X.Modules)
    (hR : ∀ U, ∃ v ≤ U, ∃ D : ChartDivisor X v, ∀ k e, ∃ L, R L ∧ IsPowerIdeal D k e L)
    (hM : IsCoherent M) :
    ∃ (J : Type) (_ : Finite J) (L : J → X.Modules) (f : ∀ j, L j ⟶ M),
      (∀ j, R (L j)) ∧ Epi (Sigma.desc f) := by
  choose v hv D hD using hR
  choose a b w rel x c hp using fun U => hM (v U)
  choose k hk using fun j : Σ U, Fin (a U) =>
    exists_hom_of_isPowerIdeal (D j.1) hM (w j.1 j.2) (x j.1 j.2)
  choose L hL hL' using fun j : Σ U, Fin (a U) => hD j.1 (k j) (w j.1 j.2)
  choose φ hφ using fun j => hk j (L j) (hL' j)
  refine ⟨_, inferInstance, L, φ, hL, epi_of_totMap_surjective _ fun U =>
    LinearMap.range_eq_top.1 (Submodule.eq_top_iff'.2 fun z => ?_)⟩
  induction z using DirectSum.induction_on with
  | zero => exact zero_mem _
  | add z z' hz hz' => exact add_mem hz hz'
  | of d z =>
    obtain ⟨ψ, rfl⟩ := (hp U ⟨U, d⟩ (hv U)).1 z
    show totOf M U d _ ∈ LinearMap.range (totMap U _)
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [← smul_totRes_totOf (hv U) (ψ i)]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨s, hs⟩ := hφ ⟨U, i⟩
    refine ⟨totRes _ (hv U) (totMap (v U) (Sigma.ι L ⟨U, i⟩) s), ?_⟩
    rw [totRes_totMap, ← totMap_comp_apply, Sigma.ι_desc, hs]

/-- The coherent modules that are flat on every open. -/
def isCoherentFlat (X : GradedRingDiagram P) : ObjectProperty X.Modules := fun L =>
  IsCoherent L ∧ ∀ U, Module.Flat (X.ring U) ((totFunctor U).obj L)

instance : (isCoherentFlat X).ContainsZero :=
  ⟨0, isZero_zero _, IsCoherent.of_isZero (isZero_zero _), fun U => by
    have : Subsingleton ((totFunctor U).obj (0 : X.Modules)) :=
      ModuleCat.subsingleton_of_isZero ((totFunctor U).map_isZero (isZero_zero _))
    infer_instance⟩

instance : (isCoherentFlat X).IsClosedUnderIsomorphisms :=
  ⟨fun e h => ⟨h.1.of_iso e, fun U => have := h.2 U
    Module.Flat.of_linearEquiv ((totFunctor U).mapIso e).toLinearEquiv.symm⟩⟩

instance : (isCoherentFlat X).IsClosedUnderFiniteProducts :=
  isClosedUnderFiniteProducts_of_biprod _ fun L L' h h' =>
    ⟨(isCoherent X).prop_biprod h.1 h'.1, fun U => by
      have := h.2 U
      have := h'.2 U
      have := Module.Flat.prod_of_flat (R := X.ring U) (M := (totFunctor U).obj L)
        (N := (totFunctor U).obj L')
      have : PreservesBinaryBiproduct L L' (totFunctor U) :=
        preservesBinaryBiproduct_of_preservesBiproduct _ _ _
      exact Module.Flat.of_linearEquiv
        ((totFunctor U).mapBiprod L L' ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv⟩

/-- The ideal sheaves of the charts are coherent and flat. -/
theorem isCoherentFlat_powerIdeal [IsNoetherianFlat X] (k : ℕ) (e : ℤ) :
    isCoherentFlat X (powerIdeal D k e).toModule := by
  obtain ⟨gen, hgen, -⟩ := isPowerIdeal_powerIdeal D k e
  exact ⟨isCoherent_powerIdeal D k e,
    fun U => flat_tot_of_freeGenerator (gen U) fun e => hgen U ⟨U, e⟩ le_rfl⟩

/-- **Every coherent sheaf is a quotient of a flat coherent one**, if every open lies in a chart
that is the complement of a divisor. -/
theorem exists_flat_cover [IsNoetherianFlat X] [HasIntersections P] [Finite P] [IsDivisorial X]
    (hM : IsCoherent M) : ∃ (L : X.Modules) (f : L ⟶ M), isCoherentFlat X L ∧ Epi f := by
  have := Abelian.hasFiniteBiproducts (C := X.Modules)
  obtain ⟨J, _, L, f, hL, hf⟩ := exists_cover (isCoherentFlat X) (fun U => by
    obtain ⟨v, hv, ⟨D⟩⟩ := IsDivisorial.exists_divisor (X := X) U
    exact ⟨v, hv, D, fun k e =>
      ⟨_, isCoherentFlat_powerIdeal D k e, isPowerIdeal_powerIdeal D k e⟩⟩) hM
  exact ⟨_, Sigma.desc f, (isCoherentFlat X).prop_of_iso (biproduct.isoCoproduct L)
    ((isCoherentFlat X).prop_of_isLimit_fan (biproduct.isLimit L) hL), hf⟩

end AlgebraicGeometry.GradedRingDiagram
