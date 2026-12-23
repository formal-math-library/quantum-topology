import Canon.Lemmas.ComplementaryLemmas.LogScheme.Cusp
import Canon.Lemmas.ComplementaryLemmas.LogScheme.StrictImmersion

/-!
# Lifts for a log étale morphism

The morphism of one-point log schemes given by the inclusion of `⟨2, 3⟩` in `ℕ` has lifts against
strict square-zero immersions `T₀ → T` into affine log schemes whose monoids allow cancellation: a
section of `M_T₀` whose square and cube extend with `n₂³ = n₃²` extends, locally in one way, so that
the local extensions glue.
-/

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry DualNumber

namespace ComplementaryLemmas

/-- A closed immersion into an affine scheme with an ideal of square zero is surjective. -/
lemma surjective_of_ker_sq_eq_bot {T₀ T : Scheme.{u}} (i : T₀ ⟶ T) [IsAffine T]
    [IsClosedImmersion i] (h : RingHom.ker i.appTop.hom ^ 2 = ⊥) : Function.Surjective i := by
  have := (IsClosedImmersion.isAffine_surjective_of_isAffine i).1
  by_contra hi
  obtain ⟨x, hx⟩ := not_forall.mp hi
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hf, hle⟩ := (isBasis_basicOpen T).exists_subset_of_mem_open
    (show x ∈ (Set.range i)ᶜ from hx) i.isClosedEmbedding.isClosed_range.isOpen_compl
  have h0 : T₀.basicOpen (i.appTop f) = ⊥ := by
    rw [← Scheme.preimage_basicOpen_top]
    exact eq_bot_iff.mpr fun y hy ↦ hle hy ⟨y, rfl⟩
  obtain ⟨n, hn⟩ := (Scheme.isNilpotent_iff_basicOpen_eq_bot _).mpr h0
  have hfn : f ^ n ∈ RingHom.ker i.appTop.hom := (map_pow i.appTop.hom f n).trans hn
  have hf0 : IsNilpotent f := ⟨n * 2, by
    rw [pow_mul, ← Ideal.mem_bot, ← h]
    exact Ideal.pow_mem_pow hfn 2⟩
  have := (Scheme.isNilpotent_iff_basicOpen_eq_bot f).mp hf0
  rw [this] at hf
  exact hf

namespace LogStructure

variable {T₀ T : Scheme.{u}} {i : T₀ ⟶ T} {L₀ : T₀.LogStructure} {L : T.LogStructure}

/-- If the sections of a log structure can be cancelled, so can its germs. -/
lemma germs_mul_left_cancel
    (hL : ∀ {V : T.Opens} {m n n' : L.monoid.obj (op V)}, m * n = m * n' → n = n') {x : T}
    {p q r : germs L x} (h : p * q = p * r) : q = r := by
  obtain ⟨U, hU, m, rfl⟩ := exists_germ_eq L p
  obtain ⟨V, hV, n, rfl⟩ := exists_germ_eq L q
  obtain ⟨W, hW, n', rfl⟩ := exists_germ_eq L r
  have hx : x ∈ U ⊓ (V ⊓ W) := ⟨hU, hV, hW⟩
  rw [← germ_res L (homOfLE inf_le_left) hx,
    ← germ_res L (homOfLE (inf_le_right.trans inf_le_left)) hx,
    ← germ_res L (homOfLE (inf_le_right.trans inf_le_right)) hx, ← map_mul, ← map_mul] at h
  obtain ⟨W', hW', j, j', h⟩ := exists_res_eq L hx hx h
  obtain rfl : j = j' := Subsingleton.elim _ _
  rw [map_mul, map_mul] at h
  rw [← germ_res L (homOfLE (inf_le_right.trans inf_le_left)) hx, ← germ_res L j hW', hL h,
    germ_res L j hW', germ_res L _ hx]

/-- A germ whose square and cube are given modulo the units over `1` can be corrected by such a
unit. -/
lemma exists_germ_pow_eq [IsClosedImmersion i] {φ : Scheme.Hom.LogMap i L₀ L} (h : φ.IsStrict)
    (hL : ∀ {V : T.Opens} {m n n' : L.monoid.obj (op V)}, m * n = m * n' → n = n') {x₀ : T₀}
    {n₂ n₃ : germs L (i x₀)} (hn : n₂ ^ 3 = n₃ ^ 2) {m₀ : germs L₀ x₀}
    (h₂ : m₀ ^ 2 = germsMap φ x₀ n₂) (h₃ : m₀ ^ 3 = germsMap φ x₀ n₃) :
    ∃ m, m ^ 2 = n₂ ∧ m ^ 3 = n₃ ∧ germsMap φ x₀ m = m₀ := by
  obtain ⟨p, rfl⟩ := (germsMap_of_isStrict h x₀).1 m₀
  obtain ⟨u, hu, hpu⟩ := (germsMap_of_isStrict h x₀).2 (p ^ 2) n₂ (by rw [map_pow, h₂])
  obtain ⟨v, hv, hpv⟩ := (germsMap_of_isStrict h x₀).2 (p ^ 3) n₃ (by rw [map_pow, h₃])
  have huv : u ^ 3 = v ^ 2 := Units.ext <| germs_mul_left_cancel hL (p := n₃ ^ 2) <| by
    push_cast
    calc n₃ ^ 2 * (u : germs L (i x₀)) ^ 3 = (u * n₂) ^ 3 := by rw [mul_pow, hn, mul_comm]
      _ = (v * n₃) ^ 2 := by rw [← hpu, ← hpv, ← pow_mul, ← pow_mul]
      _ = _ := by rw [mul_pow, mul_comm]
  have e₂ : u * (u * v⁻¹) ^ 2 = 1 := by
    rw [mul_pow, inv_pow, ← mul_assoc, ← pow_succ', huv, mul_inv_cancel]
  have e₃ : v * (u * v⁻¹) ^ 3 = 1 := by
    rw [mul_pow, inv_pow, ← mul_assoc, huv, ← pow_succ', mul_inv_cancel]
  refine ⟨p * (u * v⁻¹ : (germs L (i x₀))ˣ), ?_, ?_, ?_⟩
  · rw [mul_pow, hpu, mul_right_comm, ← Units.val_pow_eq_pow_val, ← Units.val_mul, e₂,
      Units.val_one, one_mul]
  · rw [mul_pow, hpv, mul_right_comm, ← Units.val_pow_eq_pow_val, ← Units.val_mul, e₃,
      Units.val_one, one_mul]
  · have hv' : germsMap φ x₀ ↑v⁻¹ = 1 := by
      simpa [hv] using (map_mul (germsMap φ x₀) ↑v⁻¹ ↑v).symm
    rw [map_mul, Units.val_mul, map_mul, hu, hv', mul_one, mul_one]

/-- Along a strict closed immersion which is surjective, a section whose square and cube extend to
sections with `n₂³ = n₃²` extends itself, if the log structure allows cancellation. -/
theorem exists_pow_eq [IsClosedImmersion i] {φ : Scheme.Hom.LogMap i L₀ L} (h : φ.IsStrict)
    (hi : Function.Surjective i)
    (hL : ∀ {V : T.Opens} {m n n' : L.monoid.obj (op V)}, m * n = m * n' → n = n')
    {n₂ n₃ : L.monoid.obj (op ⊤)} (hn : n₂ ^ 3 = n₃ ^ 2) {m₀ : L₀.monoid.obj (op ⊤)}
    (h₂ : m₀ ^ 2 = φ.hom.app (op ⊤) n₂) (h₃ : m₀ ^ 3 = φ.hom.app (op ⊤) n₃) :
    ∃ m, m ^ 2 = n₂ ∧ m ^ 3 = n₃ ∧ φ.hom.app (op ⊤) m = m₀ := by
  have huniq {x : T} {p q : germs L x} (h2 : p ^ 2 = q ^ 2) (h3 : p ^ 3 = q ^ 3) : p = q :=
    germs_mul_left_cancel hL (p := p ^ 2) (by rw [← pow_succ, h3, h2, ← pow_succ])
  have key (x₀ : T₀) : ∃ p : germs L (i x₀), p ^ 2 = germ L (Opens.mem_top _) n₂ ∧
      p ^ 3 = germ L (Opens.mem_top _) n₃ ∧
      germsMap φ x₀ p = germ L₀ (Opens.mem_top x₀) m₀ := by
    refine exists_germ_pow_eq h hL ?_ ?_ ?_
    · rw [← map_pow, ← map_pow, hn]
    · exact (map_pow _ m₀ 2).symm.trans ((congrArg _ h₂).trans (germsMap_germ φ _ n₂).symm)
    · exact (map_pow _ m₀ 3).symm.trans ((congrArg _ h₃).trans (germsMap_germ φ _ n₃).symm)
  have hex (x : T) : ∃ p : germs L x, p ^ 2 = germ L (Opens.mem_top _) n₂ ∧
      p ^ 3 = germ L (Opens.mem_top _) n₃ := by
    obtain ⟨x₀, rfl⟩ := hi x
    exact (key x₀).imp fun p hp ↦ ⟨hp.1, hp.2.1⟩
  choose p hp₂ hp₃ using hex
  obtain ⟨m, hm⟩ := exists_germ_eq_of_locally L p fun x ↦ by
    obtain ⟨U, hU, s, hs⟩ := exists_germ_eq L (p x)
    have h2 := hp₂ x
    have h3 := hp₃ x
    rw [← hs, ← map_pow] at h2 h3
    obtain ⟨V, hV, j, k, h2⟩ := exists_res_eq L _ _ h2
    obtain ⟨W, hW, j', k', h3⟩ := exists_res_eq L _ _ h3
    refine ⟨V ⊓ W, ⟨hV, hW⟩, L.monoid.map (homOfLE (inf_le_left.trans j.le)).op s, fun y hy ↦ ?_⟩
    rw [germ_res]
    refine huniq ?_ ?_
    · rw [hp₂, ← map_pow, ← germ_res L j hy.1, h2, germ_res]
    · rw [hp₃, ← map_pow, ← germ_res L j' hy.2, h3, germ_res]
  refine ⟨m, eq_of_germ_eq L fun x _ ↦ ?_, eq_of_germ_eq L fun x _ ↦ ?_,
    eq_of_germ_eq L₀ fun x₀ _ ↦ ?_⟩
  · rw [map_pow, hm, hp₂]
  · rw [map_pow, hm, hp₃]
  · obtain ⟨q, hq₂, hq₃, hq⟩ := key x₀
    refine (germsMap_germ φ (Opens.mem_top _) m).symm.trans ?_
    rw [hm]
    exact (congrArg _ (huniq ((hp₂ _).trans hq₂.symm) ((hp₃ _).trans hq₃.symm))).trans hq

end LogStructure

section ToSpec

variable {T : Scheme.{u}} {R : CommRingCat.{u}}

/-- Morphisms to an affine scheme are equal if they agree on its functions. -/
lemma toSpec_ext {g g' : T ⟶ Spec R}
    (h : ∀ r, g.appTop (LogRing.toOpen R ⊤ r) = g'.appTop (LogRing.toOpen R ⊤ r)) : g = g' := by
  refine ext_of_isAffine ?_
  rw [← cancel_epi (Scheme.ΓSpecIso R).inv]
  ext r
  have := h r
  rwa [LogRing.toOpen_top] at this

/-- Every ring map to the global functions is given by a morphism to the affine scheme. -/
lemma exists_toSpec (φ : R →+* Γ(T, ⊤)) :
    ∃ g : T ⟶ Spec R, ∀ r, g.appTop (LogRing.toOpen R ⊤ r) = φ r := by
  refine ⟨T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ), fun r ↦ ?_⟩
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  refine (congrArg T.toSpecΓ.appTop (LogRing.map_app_toOpen (CommRingCat.ofHom φ) ⊤ r)).trans ?_
  refine (congrArg T.toSpecΓ.appTop (LogRing.toOpen_top Γ(T, ⊤) (φ r))).trans ?_
  rw [Scheme.toSpecΓ_appTop]
  exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso Γ(T, ⊤)) _

end ToSpec

namespace Cusp

variable (k : Type u) [Field k]

/-- A map from the monoid `⟨2, 3⟩` with values `m²` and `m³` at `2` and `3` is `n ↦ mⁿ`. -/
lemma map_cuspMonoid {M : Type*} [CommMonoid M] (f : cuspMonoid →* M) (m : M)
    (h₂ : f ⟨.ofAdd 2, show 2 ≠ 1 by decide⟩ = m ^ 2)
    (h₃ : f ⟨.ofAdd 3, show 3 ≠ 1 by decide⟩ = m ^ 3) :
    ∀ (n : ℕ) (hn : n ≠ 1), f ⟨.ofAdd n, hn⟩ = m ^ n
  | 0, _ => (map_one f).trans (pow_zero m).symm
  | 1, hn => absurd rfl hn
  | 2, _ => h₂
  | 3, _ => h₃
  | n + 4, _ => by
    have := map_mul f ⟨.ofAdd (n + 2), by change n + 2 ≠ 1; omega⟩ ⟨.ofAdd 2, show 2 ≠ 1 by decide⟩
    rw [map_cuspMonoid f m h₂ h₃ (n + 2) (by omega), h₂, ← pow_add] at this
    exact this

/-- Maps from `G × ℕ` agree if they agree on `G` and at `1`. -/
lemma prod_nat_ext {G M : Type*} [CommMonoid G] [CommMonoid M] {f g : G × Multiplicative ℕ →* M}
    (h₁ : ∀ u, f (u, 1) = g (u, 1)) (h₂ : f (1, .ofAdd 1) = g (1, .ofAdd 1)) : f = g := by
  refine MonoidHom.ext fun ⟨u, n⟩ ↦ ?_
  have h : (u, n) = (u, 1) * (1, .ofAdd 1) ^ n.toAdd := by
    rw [Prod.pow_mk, one_pow, ← ofAdd_nsmul, smul_eq_mul, mul_one, Prod.mk_mul_mk, mul_one, one_mul]
    rfl
  rw [h, map_mul, map_mul, map_pow, map_pow, h₁, h₂]

variable {k} in
/-- A ring map from `k` and an element of square zero give a ring map from `k[ε]`. -/
lemma exists_dualNumber_hom {R : Type*} [CommRing R] (β : k →+* R) {e : R} (he : e * e = 0) :
    ∃ Φ : k[ε] →+* R, (∀ c, Φ (algebraMap k k[ε] c) = β c) ∧ Φ ε = e := by
  let _ := β.toAlgebra
  let F : k[ε] →ₐ[k] R := DualNumber.lift ⟨(Algebra.ofId k R, e), he, fun _ ↦ Commute.all _ _⟩
  exact ⟨F, fun c ↦ F.commutes c, DualNumber.lift_apply_eps _⟩

/-- The function under a value of a morphism to a one-point spectrum. -/
lemma α_values {A : LogRing.{u}} [Subsingleton (Spec A.ring)] {T : LogScheme.{u}} (f : T.Hom A.spec)
    (p : A.monoid) : (T.logStructure.α.app (op ⊤)).hom (LogRing.values f p) =
      f.base.appTop (LogRing.toOpen A.ring ⊤ (A.α p)) :=
  f.logMap.comm ⊤ (A.global p)

/-- Two morphisms to a one-point spectrum over the same morphism of schemes have the same value at
an invertible element. -/
lemma values_eq_of_isUnit {A : LogRing.{u}} [Subsingleton (Spec A.ring)] {T : LogScheme.{u}}
    {f f' : T.Hom A.spec} (h : f.base = f'.base) {p : A.monoid} (hp : IsUnit (A.α p)) :
    LogRing.values f p = LogRing.values f' p :=
  LogStructure.eq_of_α_eq _ ((α_values f p).symm ▸ (hp.map _).map f.base.appTop.hom)
    ((α_values f p).trans ((congrArg (fun g : T.toScheme ⟶ Spec A.ring ↦
      g.appTop (LogRing.toOpen A.ring ⊤ (A.α p))) h).trans (α_values f' p).symm))

variable {k}

/-- The morphism of the inclusion of `⟨2, 3⟩` in `ℕ` has lifts against strict square-zero immersions
`T₀ → T` with `T` affine, if the log structure of `T` allows cancellation. -/
theorem exists_lift {T₀ T : LogScheme.{u}} (i : T₀.Hom T) (a : T₀.Hom (fatRing k).spec)
    (b : T.Hom (cuspRing k).spec) [IsAffine T.toScheme] [IsClosedImmersion i.base]
    (hs : i.logMap.IsStrict) (hker : RingHom.ker i.base.appTop.hom ^ 2 = ⊥)
    (hT : ∀ {V : T.toScheme.Opens} {m n n' : T.logStructure.monoid.obj (op V)},
      m * n = m * n' → n = n')
    (h : a.comp (LogRing.specMap (cuspToFat k)) = i.comp b) :
    ∃ g : T.Hom (fatRing k).spec, i.comp g = a ∧ g.comp (LogRing.specMap (cuspToFat k)) = b := by
  let L := T.logStructure
  let N : cuspMonoid →* L.monoid.obj (op ⊤) := (LogRing.values b).comp (MonoidHom.inr _ _)
  have hN (n : ℕ) (hn : n ≠ 1) : LogRing.values a (1, .ofAdd 1) ^ n =
      i.logMap.hom.app (op ⊤) (N ⟨.ofAdd n, hn⟩) := by
    have h1 : ((1 : k[ε]ˣ), Multiplicative.ofAdd 1) ^ n = (1, .ofAdd n) := by
      rw [Prod.pow_mk, one_pow, ← ofAdd_nsmul, smul_eq_mul, mul_one]
    have h2 : (cuspToFat k).monoid (1, ⟨.ofAdd n, hn⟩) = (1, .ofAdd n) :=
      Prod.ext (map_one (Units.map (algebraMap k k[ε]).toMonoidHom)) rfl
    refine (map_pow (LogRing.values a) _ n).symm.trans ((congrArg _ (h1.trans h2.symm)).trans ?_)
    exact (DFunLike.congr_fun (LogRing.values_comp_specMap a (cuspToFat k)) _).symm.trans
      (DFunLike.congr_fun (congrArg LogRing.values h) _)
  obtain ⟨m, h₂, h₃, hm⟩ := LogStructure.exists_pow_eq hs (surjective_of_ker_sq_eq_bot i.base hker)
    (L := L) hT (n₂ := N ⟨.ofAdd 2, show 2 ≠ 1 by decide⟩)
    (n₃ := N ⟨.ofAdd 3, show 3 ≠ 1 by decide⟩)
    (by rw [← map_pow, ← map_pow]; rfl) (hN 2 _) (hN 3 _)
  -- the ring map
  let β : k →+* Γ(T.toScheme, ⊤) := b.base.appTop.hom.comp (LogRing.toOpen (.of k) ⊤)
  let e : Γ(T.toScheme, ⊤) := (L.α.app (op ⊤)).hom m
  have he : e * e = 0 := by
    have h0 : (cuspRing k).α (1, ⟨.ofAdd 2, show 2 ≠ 1 by decide⟩) = 0 :=
      (mul_eq_zero_of_right _ (zero_pow (M₀ := k) two_ne_zero))
    refine (map_mul (L.α.app (op ⊤)).hom m m).symm.trans ((congrArg _ ((pow_two m).symm.trans
      h₂)).trans ((α_values b _).trans ((congrArg β h0).trans (map_zero β))))
  obtain ⟨Φ, hΦ, hΦε⟩ := exists_dualNumber_hom β he
  obtain ⟨g, hg⟩ := exists_toSpec (R := .of k[ε]) Φ
  -- the map of monoids
  let q : k[ε]ˣ × Multiplicative ℕ →* L.monoid.obj (op ⊤) :=
    ((Units.coeHom _).comp ((LogStructure.unitsEquiv L ⊤).symm.toMonoidHom.comp
      (Units.map Φ.toMonoidHom))).coprod (powersHom _ m)
  have hq (p) : (L.α.app (op ⊤)).hom (q p) = g.appTop (LogRing.toOpen (fatRing k).ring ⊤
      ((fatRing k).α p)) := by
    obtain ⟨u, n⟩ := p
    refine Eq.trans ?_ (hg _).symm
    refine (map_mul (L.α.app (op ⊤)).hom _ _).trans ?_
    refine Eq.trans ?_ (map_mul Φ (u : k[ε]) (ε ^ n.toAdd)).symm
    refine congrArg₂ _ (LogStructure.α_unitsEquiv_symm L _) ?_
    rw [map_pow, hΦε]
    exact map_pow (L.α.app (op ⊤)).hom m n.toAdd
  let g' : T.Hom (fatRing k).spec := ⟨g, LogRing.ofGlobal (A := fatRing k) hq⟩
  have hg' (p) : LogRing.values g' p = q p := LogRing.ofGlobal_global (A := fatRing k) hq p
  have hbase : i.base ≫ g = a.base := by
    have key : i.base.appTop.hom.comp Φ =
        a.base.appTop.hom.comp (LogRing.toOpen (.of k[ε]) ⊤) := by
      refine DualNumber.ringHom_ext (RingHom.ext fun c ↦ ?_) ?_
      · have h1 : i.base.appTop (β c) = a.base.appTop ((Spec.map (CommRingCat.ofHom
            (algebraMap k k[ε]))).appTop (LogRing.toOpen (.of k) ⊤ c)) :=
          congrArg (fun f : T₀.Hom (cuspRing k).spec ↦
            f.base.appTop (LogRing.toOpen (.of k) ⊤ c)) h.symm
        exact (congrArg i.base.appTop (hΦ c)).trans (h1.trans (congrArg a.base.appTop
          (LogRing.map_app_toOpen (CommRingCat.ofHom (algebraMap k k[ε])) ⊤ c)))
      · have h1 : (fatRing k).α (1, .ofAdd 1) = (ε : k[ε]) :=
          (one_mul ((ε : k[ε]) ^ 1)).trans (pow_one _)
        refine (congrArg i.base.appTop hΦε).trans ((i.logMap.comm ⊤ m).symm.trans
          ((congrArg (T₀.logStructure.α.app (op ⊤)).hom hm).trans ((α_values a _).trans
            (congrArg (fun r : k[ε] ↦ a.base.appTop (LogRing.toOpen (.of k[ε]) ⊤ r)) h1))))
    exact toSpec_ext fun r ↦ (congrArg i.base.appTop (hg r)).trans (DFunLike.congr_fun key r)
  have hq1 : q (1, .ofAdd 1) = m := by
    change ((LogStructure.unitsEquiv L ⊤).symm (Units.map Φ.toMonoidHom 1) :
      L.monoid.obj (op ⊤)) * m ^ 1 = m
    rw [map_one, map_one, Units.val_one, one_mul, pow_one]
  have hbase' : g ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[ε])) = b.base :=
    toSpec_ext fun r ↦ (congrArg g.appTop (LogRing.map_app_toOpen
      (CommRingCat.ofHom (algebraMap k k[ε])) ⊤ r)).trans ((hg _).trans (hΦ r))
  refine ⟨g', LogRing.hom_ext hbase ?_, LogRing.hom_ext ?_ ?_⟩
  · refine prod_nat_ext (fun u ↦ values_eq_of_isUnit hbase ?_) ?_
    · exact u.isUnit.mul (show IsUnit ((ε : k[ε]) ^ 0) from pow_zero (ε : k[ε]) ▸ isUnit_one)
    · exact (congrArg (i.logMap.hom.app (op ⊤)) ((hg' _).trans hq1)).trans hm
  · exact hbase'
  · refine MonoidHom.ext fun ⟨u, n, hn⟩ ↦ ?_
    have h1 : ((u, ⟨n, hn⟩) : kˣ × cuspMonoid) = (u, 1) * (1, ⟨n, hn⟩) := by
      rw [Prod.mk_mul_mk, mul_one, one_mul]
    have h2 : q (1, .ofAdd 1) ^ n.toAdd = q (1, n) := by
      rw [← map_pow, Prod.pow_mk, one_pow, ← ofAdd_nsmul, smul_eq_mul, mul_one]
      rfl
    refine (congrArg _ h1).trans ((map_mul _ _ _).trans (Eq.trans ?_
      ((congrArg (LogRing.values b) h1).trans (map_mul (LogRing.values b) _ _)).symm))
    refine congrArg₂ _ (values_eq_of_isUnit hbase' ?_) ?_
    · exact u.isUnit.mul (show IsUnit ((0 : k) ^ 0) from pow_zero (0 : k) ▸ isUnit_one)
    · have h3 : (cuspToFat k).monoid (1, ⟨n, hn⟩) = (1, n) :=
        Prod.ext (map_one (Units.map (algebraMap k k[ε]).toMonoidHom)) rfl
      refine (DFunLike.congr_fun (LogRing.values_comp_specMap g' (cuspToFat k)) _).trans
        ((congrArg (LogRing.values g') h3).trans ((hg' _).trans (h2.symm.trans ?_)))
      rw [hq1]
      exact (map_cuspMonoid N m h₂.symm h₃.symm n.toAdd hn).symm

variable (k) in
/-- The morphism of the inclusion of `⟨2, 3⟩` in `ℕ` is locally of finite presentation. -/
lemma locallyOfFinitePresentation_cuspToFat :
    LocallyOfFinitePresentation (LogRing.specMap (cuspToFat k)).base := by
  have : Module.Finite k k[ε] := inferInstanceAs (Module.Finite k (k × k))
  change LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap k k[ε])))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
  exact RingHom.finitePresentation_algebraMap.mpr
    (Algebra.FinitePresentation.of_finiteType.mp inferInstance)

end Cusp

end ComplementaryLemmas
