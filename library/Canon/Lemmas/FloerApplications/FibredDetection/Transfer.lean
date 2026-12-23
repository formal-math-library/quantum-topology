/-
Moving paths of the cover into the germ by free cocycles and rigidity.
-/
import Canon.Lemmas.FloerApplications.FibredDetection.CocycleBasis
import Canon.Lemmas.FloerApplications.FibredDetection.GroupCocycle
import Canon.Lemmas.FloerApplications.FibredDetection.ResiduallyTwo
import Canon.Lemmas.FloerApplications.FibredDetection.Rigidity

/-!
# Paths of the cover pushed into the germ

A space `X` lies over a set `P` with a germ `S` whose group is free, and cocycles modulo two on
`X` that are trivial over the germ are trivial between points over the germ.  Then the germ is
path connected.  Let further a part `Ω` of `X` come from a part `W` with a free basis over the
germ, and let `B ⊆ Ω` be an equivalence into `X`.  A path of `B` with ends over the germ then maps
to a path homotopic in `P` into the germ: its class in the free group of the germ and the basis
agrees in every finite two-group with its retraction to the group of the germ, hence is equal to
it.

## Main results

* `FarFloer.FibredDetection.joinedIn_of_rigid`
* `FarFloer.FibredDetection.exists_homotopicIn_of_free_basis`
-/

open Set Topology unitInterval VanKampen

namespace FarFloer.FibredDetection

variable {X : Type*} [TopologicalSpace X] {N : Type} [TopologicalSpace N] {P S : Set N}

/-- A homomorphism carries a cocycle to a cocycle. -/
private theorem mapHom {H G : Type*} [Group H] [Group G] {U : Set X}
    {Φ : ∀ a b : X, Path a b → H} (hΦ : IsCocycleOn U Φ) (κ : H →* G) :
    IsCocycleOn U fun a b p => κ (Φ a b p) :=
  ⟨fun p q hp hq => by simp only [hΦ.1 p q hp hq, map_mul],
    fun p q hp hq h => congrArg κ (hΦ.2 p q hp hq h)⟩

/-- **The germ is connected.**  If mod two cocycles trivial over `S` are trivial between points
over `S`, two points over `S` joined in `X` lie over points joined in `S`. -/
theorem joinedIn_of_rigid (π : C(X, N))
    (hrigid : ∀ d : ∀ a b : X, Path a b → Multiplicative (ZMod 2), IsCocycleOn univ d →
      (∀ {a b : X} (p : Path a b), (∀ t, p t ∈ π ⁻¹' S) → d _ _ p = 1) →
      ∀ {a b : X}, a ∈ π ⁻¹' S → b ∈ π ⁻¹' S → ∀ p : Path a b, (∀ t, p t ∈ univ) → d _ _ p = 1)
    {x y : X} (hx : π x ∈ S) (hy : π y ∈ S) (hxy : Joined x y) : JoinedIn S (π x) (π y) := by
  classical
  let g : N → Multiplicative (ZMod 2) :=
    fun z => if JoinedIn S (π x) z then Multiplicative.ofAdd 1 else 1
  have hd : IsCocycleOn (univ : Set X) fun a b _ => (g (π a))⁻¹ * g (π b) :=
    ⟨fun _ _ _ _ => by group, fun _ _ _ _ _ => rfl⟩
  have h := hrigid _ hd (fun {a b} p hp => by
    have hj : JoinedIn S (π a) (π b) :=
      ⟨p.map π.continuous, fun t => hp t⟩
    have : g (π a) = g (π b) := by
      simp only [g]
      exact if_congr ⟨fun h => h.trans hj, fun h => h.trans hj.symm⟩ rfl rfl
    simp [this]) hx hy hxy.somePath fun _ => trivial
  by_contra hne
  simp only [g, if_pos (JoinedIn.refl hx), if_neg hne, mul_one, inv_eq_one] at h
  exact absurd h (by decide)

/-- **Paths pushed into the germ.** -/
theorem exists_homotopicIn_of_free_basis (hSP : S ⊆ P) (hS : IsPathConnected S)
    (hfree : ∀ o : S, IsFreeGroup (FundamentalGroup S o)) (hP : IsPathConnected P) (π : C(X, N))
    (hπ : ∀ x, π x ∈ P)
    (hjoin : ∀ x : X, ∃ y ∈ π ⁻¹' S, ∃ η : Path x y, ∀ t, η t ∈ univ)
    (hrigid : ∀ d : ∀ a b : X, Path a b → Multiplicative (ZMod 2), IsCocycleOn univ d →
      (∀ {a b : X} (p : Path a b), (∀ t, p t ∈ π ⁻¹' S) → d _ _ p = 1) →
      ∀ {a b : X}, a ∈ π ⁻¹' S → b ∈ π ⁻¹' S → ∀ p : Path a b, (∀ t, p t ∈ univ) → d _ _ p = 1)
    {B Ω W : Set X} (hUB : π ⁻¹' S ⊆ B) (hB : IsGroupoidEquiv B univ) (hBΩ : B ⊆ Ω)
    (hW : IsGroupoidEquiv W Ω) (hUW : π ⁻¹' S ⊆ W) {ι : Type} {c c' : ι → X}
    {e : ∀ i, Path (c i) (c' i)} (he : IsCocycleBasis W (π ⁻¹' S) e)
    {x y : X} (hx : π x ∈ S) (hy : π y ∈ S) (w : Path x y) (hw : ∀ t, w t ∈ B) :
    ∃ q : Path (π x) (π y), (∀ t, q t ∈ S) ∧ (w.map π.continuous).HomotopicIn P q := by
  classical
  obtain ⟨o, ho⟩ := hS.nonempty
  have := hfree ⟨o, ho⟩
  obtain ⟨μ₀, hμ₀, hμloop, -, hμinj⟩ := exists_isCocycleOn_fundamentalGroup hP (hSP ho)
  obtain ⟨Λ', hΛ', hΛloop, hΛsurj, -⟩ := exists_isCocycleOn_fundamentalGroup hS ho
  let inc : FundamentalGroup S ⟨o, ho⟩ →* FundamentalGroup P ⟨o, hSP ho⟩ :=
    FundamentalGroup.map (ContinuousMap.inclusion hSP) _
  -- gauge the cocycle of `P` so that on `S` it is the image of that of `S`
  have hloops : ∀ (q : Path o o), (∀ t, q t ∈ S) → μ₀ _ _ q = inc (Λ' _ _ q) := fun q hq => by
    rw [hμloop q fun t => hSP (hq t), hΛloop q hq, map_inv]
    rfl
  have hj : ∀ z ∈ S, ∃ η : Path o z, ∀ t, η t ∈ S := fun z hz =>
    ⟨(hS.joinedIn o ho z hz).somePath, (hS.joinedIn o ho z hz).somePath_mem⟩
  choose η hη using hj
  let u : N → FundamentalGroup P ⟨o, hSP ho⟩ := fun z =>
    if hz : z ∈ S then (μ₀ _ _ (η z hz))⁻¹ * inc (Λ' _ _ (η z hz)) else 1
  let μ : ∀ a b : N, Path a b → FundamentalGroup P ⟨o, hSP ho⟩ :=
    fun a b p => (u a)⁻¹ * μ₀ a b p * u b
  have hμ : IsCocycleOn P μ := hμ₀.gauge u
  have hμS : ∀ {a b : N} (p : Path a b), (∀ t, p t ∈ S) → μ _ _ p = inc (Λ' _ _ p) := by
    intro a b p hp
    have ha : a ∈ S := by simpa using hp 0
    have hb : b ∈ S := by simpa using hp 1
    have hl := Path.trans_mem (hη a ha) (Path.trans_mem hp (Path.symm_mem (hη b hb)))
    have key := hloops _ hl
    have hP₀ := hμ₀.mono hSP
    rw [hP₀.1 _ _ (hη a ha) (Path.trans_mem hp (Path.symm_mem (hη b hb))),
      hP₀.1 _ _ hp (Path.symm_mem (hη b hb)), hP₀.symm _ (hη b hb),
      hΛ'.1 _ _ (hη a ha) (Path.trans_mem hp (Path.symm_mem (hη b hb))),
      hΛ'.1 _ _ hp (Path.symm_mem (hη b hb)), hΛ'.symm _ (hη b hb), map_mul, map_mul, map_inv,
      ← mul_assoc, ← mul_assoc, mul_inv_eq_iff_eq_mul] at key
    simp only [μ, u, dif_pos ha, dif_pos hb]
    calc _ = (inc (Λ' _ _ (η a ha)))⁻¹ * (μ₀ _ _ (η a ha) * μ₀ _ _ p) * (μ₀ _ _ (η b hb))⁻¹ *
          inc (Λ' _ _ (η b hb)) := by group
      _ = _ := by rw [key]; group
  -- the free group of the germ and the basis
  let J := IsFreeGroup.Generators (FundamentalGroup S ⟨o, ho⟩)
  let free : FundamentalGroup S ⟨o, ho⟩ ≃* FreeGroup J := IsFreeGroup.toFreeGroup _
  let inl : FreeGroup J →* FreeGroup (J ⊕ ι) := FreeGroup.map Sum.inl
  let proj : FreeGroup (J ⊕ ι) →* FreeGroup J :=
    FreeGroup.lift (Sum.elim FreeGroup.of fun _ => 1)
  have hproj : ∀ z, proj (inl z) = z := fun z => by
    rw [← MonoidHom.comp_apply, show proj.comp inl = MonoidHom.id _ from
      FreeGroup.ext_hom _ _ fun j => by simp [proj, inl], MonoidHom.id_apply]
  let back : FreeGroup (J ⊕ ι) →* FundamentalGroup P ⟨o, hSP ho⟩ := FreeGroup.lift
    (Sum.elim (fun j => inc (free.symm (FreeGroup.of j)))
      fun i => μ _ _ ((e i).map π.continuous))
  have hback : ∀ g, back (inl (free g)) = inc g := fun g => by
    rw [← MonoidHom.comp_apply, show back.comp inl = inc.comp free.symm.toMonoidHom from
      FreeGroup.ext_hom _ _ fun j => by simp [back, inl]]
    simp
  obtain ⟨F₀, hF₀, hF₀U, hF₀e⟩ := he.exists_extension
    (fun a b p => inl (free (Λ' _ _ (p.map π.continuous))))
    (mapHom (hΛ'.comap π.continuous) (inl.comp free.toMonoidHom)) fun i => FreeGroup.of (.inr i)
  obtain ⟨F, hF, hFW⟩ := hW.extends' hF₀
  have hFU : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ π ⁻¹' S) →
      F _ _ p = inl (free (Λ' _ _ (p.map π.continuous))) := fun p hp =>
    (hFW p fun t => hUW (hp t)).trans (hF₀U p hp)
  -- the retraction of the class is the class
  have hret : F _ _ w = inl (proj (F _ _ w)) := by
    by_contra hne
    obtain ⟨G, _, _, θ, hG, hθ⟩ :=
      exists_finite_two_group_apply_ne_one (g := (F _ _ w)⁻¹ * inl (proj (F _ _ w)))
        (mt inv_mul_eq_one.1 hne)
    obtain ⟨Ψ₁, hΨ₁, hΨ₁e⟩ := hB.extends' (mapHom (hF.mono hBΩ) θ)
    obtain ⟨Ψ₂, hΨ₂, hΨ₂e⟩ := hB.extends' (mapHom (hF.mono hBΩ) (θ.comp (inl.comp proj)))
    have heq := eq_of_eqOn_of_isPGroup_two (subset_univ _) (fun z _ => hjoin z) hrigid hG hΨ₁ hΨ₂
      (fun p hp => by
        rw [hΨ₁e p fun t => hUB (hp t), hΨ₂e p fun t => hUB (hp t)]
        simp [hFU p hp, hproj]) hx hy w fun _ => trivial
    rw [hΨ₁e w hw, hΨ₂e w hw] at heq
    exact hθ (by rw [map_mul, map_inv, inv_mul_eq_one]; simpa using heq)
  -- on paths of `W` over the germ the class maps to the class in `P`
  have hμW : IsCocycleOn W fun a b p => μ _ _ (p.map π.continuous) :=
    (hμ.comap π.continuous).mono fun z _ => hπ z
  have hμΩ : IsCocycleOn Ω fun a b p => μ _ _ (p.map π.continuous) :=
    (hμ.comap π.continuous).mono fun z _ => hπ z
  have hbW : ∀ {a b : X}, a ∈ π ⁻¹' S → b ∈ π ⁻¹' S → ∀ p : Path a b, (∀ t, p t ∈ W) →
      back (F _ _ p) = μ _ _ (p.map π.continuous) := fun {a b} ha hb p hp =>
    he.eq_of_eq (fun a b q => back (F a b q)) _ (mapHom (hF.mono hW.subset) back) hμW
      (fun q hq => by
        show back (F _ _ q) = _
        rw [hFU q hq, hback, hμS _ fun t => hq t])
      (fun i => by
        show back (F _ _ (e i)) = _
        rw [hFW _ (he.mem i), hF₀e i]
        simp [back]) p hp ha hb
  -- gauge, to use uniqueness on `Ω`
  have htrack : ∀ z ∈ W, ∃ a ∈ π ⁻¹' S, ∃ ξ : Path z a, ∀ t, ξ t ∈ W := fun z hz => by
    obtain ⟨a, ha, hj⟩ := he.joined z hz
    exact ⟨a, ha, hj.somePath, hj.somePath_mem⟩
  choose r hr ξ hξ using htrack
  let v : X → FundamentalGroup P ⟨o, hSP ho⟩ := fun z => if z ∈ π ⁻¹' S then 1 else
    if hz : z ∈ W then back (F _ _ (ξ z hz)) * (μ _ _ ((ξ z hz).map π.continuous))⁻¹ else 1
  have hv : ∀ z (hz : z ∈ W),
      v z = back (F _ _ (ξ z hz)) * (μ _ _ ((ξ z hz).map π.continuous))⁻¹ := fun z hz => by
    by_cases hzS : z ∈ π ⁻¹' S
    · rw [show v z = 1 from if_pos hzS, hbW hzS (hr z hz) _ (hξ z hz), mul_inv_cancel]
    · simp only [v, if_neg hzS, dif_pos hz]
  have hgauge : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ W) →
      (v a)⁻¹ * back (F _ _ p) * v b = μ _ _ (p.map π.continuous) := by
    intro a b p hp
    have ha : a ∈ W := by simpa using hp 0
    have hb : b ∈ W := by simpa using hp 1
    have key := hbW (hr a ha) (hr b hb) _
      (Path.trans_mem (Path.symm_mem (hξ a ha)) (Path.trans_mem hp (hξ b hb)))
    have expand : ∀ {Θ : ∀ a b : X, Path a b → FundamentalGroup P ⟨o, hSP ho⟩}, IsCocycleOn W Θ →
        Θ _ _ ((ξ a ha).symm.trans (p.trans (ξ b hb))) =
          (Θ _ _ (ξ a ha))⁻¹ * (Θ _ _ p * Θ _ _ (ξ b hb)) := fun hΘ => by
      rw [hΘ.1 _ _ (Path.symm_mem (hξ a ha)) (Path.trans_mem hp (hξ b hb)),
        hΘ.1 _ _ hp (hξ b hb), hΘ.symm _ (hξ a ha)]
    have k₁ := expand (mapHom (hF.mono hW.subset) back)
    have k₂ := expand hμW
    beta_reduce at k₁ k₂
    rw [k₁, k₂] at key
    rw [hv a ha, hv b hb]
    calc _ = μ _ _ ((ξ a ha).map π.continuous) * ((back (F _ _ (ξ a ha)))⁻¹ *
          (back (F _ _ p) * back (F _ _ (ξ b hb)))) * (μ _ _ ((ξ b hb).map π.continuous))⁻¹ := by
            group
      _ = _ := by rw [key]; group
  have hwΩ : ∀ t, w t ∈ Ω := fun t => hBΩ (hw t)
  have hbw : back (F _ _ w) = μ _ _ (w.map π.continuous) := by
    have := hW.toIsGroupoidOnto.eq_of_eqOn ((mapHom hF back).gauge v) hμΩ
      (fun p hp => hgauge p hp) (hUW hx) (hUW hy) w hwΩ
    beta_reduce at this
    rw [show v x = 1 from if_pos hx, show v y = 1 from if_pos hy, inv_one, one_mul, mul_one]
      at this
    exact this
  -- a path of the germ of the same class
  obtain ⟨q, hq, hqv⟩ := hΛsurj (free.symm (proj (F _ _ w))) hx hy
  refine ⟨q, hq, hμinj _ q (fun t => hπ (w t)) (fun t => hSP (hq t)) ?_⟩
  have heq : μ _ _ (w.map π.continuous) = μ _ _ q := by
    rw [← hbw, hμS q hq, hqv, hret, ← hback, MulEquiv.apply_symm_apply, hproj]
  exact mul_left_cancel (mul_right_cancel heq)

end FarFloer.FibredDetection
