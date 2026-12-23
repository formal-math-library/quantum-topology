/-
Comparing square-zero endomorphisms by filtrations.
-/
import Canon.ChainFactorization.DGModule

/-!
# Quasi-isomorphisms from filtrations and short exact sequences

For modules with endomorphisms `d`, `d ∘ d = 0`, and maps between them:

* `ChainFactorization.IsHomologyIso.of_exact`: a map of short exact sequences whose outer maps are
  quasi-isomorphisms has a quasi-isomorphism in the middle.
* `ChainFactorization.IsHomologyIso.of_filtration`: a filtered map is a quasi-isomorphism if it
  is one on every graded piece, for exhaustive filtrations that start at zero.
* `ChainFactorization.isHomologyIso_mkQ`: dividing by an acyclic stable submodule is a
  quasi-isomorphism.
* `ChainFactorization.IsHomologyIso.of_comp_right`, `.of_comp_left`: two out of three.
-/

universe w v₁ v₂ v₃ v₄ v₅ v₆

namespace ChainFactorization

variable {R : Type w} [CommRing R] {M : Type v₁} [AddCommGroup M] [Module R M] {N : Type v₂}
  [AddCommGroup N] [Module R N] {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f : M →ₗ[R] N}

/-- A map that commutes with the endomorphisms and is bijective is a quasi-isomorphism. -/
theorem IsHomologyIso.of_bijective (hf : f ∘ₗ dM = dN ∘ₗ f) (hb : Function.Bijective f) :
    IsHomologyIso dM dN f := by
  have comm : ∀ x, f (dM x) = dN (f x) := fun x => LinearMap.congr_fun hf x
  refine ⟨hf, fun x _ ⟨w, hw⟩ => ?_, fun z hz => ?_⟩
  · obtain ⟨y, rfl⟩ := hb.2 w
    exact ⟨y, hb.1 (by rw [comm, hw])⟩
  · obtain ⟨x, rfl⟩ := hb.2 z
    exact ⟨x, hb.1 (by rw [comm, hz, map_zero]), by rw [sub_self]; exact zero_mem _⟩

section Comp

variable {P : Type v₃} [AddCommGroup P] [Module R P] {dP : P →ₗ[R] P} {g : N →ₗ[R] P}

/-- If `g` and `g ∘ f` are quasi-isomorphisms, so is a chain map `f`. -/
theorem IsHomologyIso.of_comp_left (hf : f ∘ₗ dM = dN ∘ₗ f) (hg : IsHomologyIso dN dP g)
    (h : IsHomologyIso dM dP (g ∘ₗ f)) : IsHomologyIso dM dN f := by
  have cf : ∀ x, f (dM x) = dN (f x) := fun x => LinearMap.congr_fun hf x
  have cg : ∀ x, g (dN x) = dP (g x) := fun x => LinearMap.congr_fun hg.1 x
  refine ⟨hf, fun x hx ⟨w, hw⟩ => h.2.1 x hx ⟨g w, ?_⟩, fun z hz => ?_⟩
  · rw [LinearMap.comp_apply, ← hw, cg]
  · obtain ⟨x, hx, hx'⟩ := h.2.2 (g z) (by rw [← cg, hz, map_zero])
    refine ⟨x, hx, hg.2.1 _ ?_ (by rwa [map_sub])⟩
    rw [map_sub, hz, ← cf, hx, map_zero, sub_zero]

/-- If `f` and `g ∘ f` are quasi-isomorphisms, so is a chain map `g`. -/
theorem IsHomologyIso.of_comp_right (hg : g ∘ₗ dN = dP ∘ₗ g) (hf : IsHomologyIso dM dN f)
    (h : IsHomologyIso dM dP (g ∘ₗ f)) : IsHomologyIso dN dP g := by
  have cg : ∀ x, g (dN x) = dP (g x) := fun x => LinearMap.congr_fun hg x
  refine ⟨hg, fun y hy ⟨w, hw⟩ => ?_, fun z hz => ?_⟩
  · obtain ⟨x, hx, u, hu⟩ := hf.2.2 y hy
    obtain ⟨a, rfl⟩ := h.2.1 x hx ⟨w - g u, by
      rw [map_sub, hw, ← cg, hu, map_sub, LinearMap.comp_apply]; abel⟩
    refine ⟨f a + u, ?_⟩
    rw [map_add, hu, ← LinearMap.comp_apply, ← hf.1, LinearMap.comp_apply]
    abel
  · obtain ⟨x, hx, hx'⟩ := h.2.2 z hz
    exact ⟨f x, by rw [← LinearMap.comp_apply, ← hf.1, LinearMap.comp_apply, hx, map_zero], hx'⟩

end Comp

section Exact

variable {A : Type v₃} [AddCommGroup A] [Module R A] {A' : Type v₄} [AddCommGroup A'] [Module R A']
  {P : Type v₅} [AddCommGroup P] [Module R P] {P' : Type v₆} [AddCommGroup P'] [Module R P']
  {dA : A →ₗ[R] A} {dA' : A' →ₗ[R] A'} {dP : P →ₗ[R] P} {dP' : P' →ₗ[R] P'}
  {i : A →ₗ[R] M} {i' : A' →ₗ[R] N} {π : M →ₗ[R] P} {π' : N →ₗ[R] P'}
  {fA : A →ₗ[R] A'} {fP : P →ₗ[R] P'}

/-- **Five lemma.** A map of short exact sequences whose outer maps are quasi-isomorphisms is a
quasi-isomorphism in the middle. -/
theorem IsHomologyIso.of_exact (hsq : dM ∘ₗ dM = 0) (hsq' : dN ∘ₗ dN = 0)
    (hcomm : f ∘ₗ dM = dN ∘ₗ f) (hi : Function.Injective i) (hi' : Function.Injective i')
    (hex : Function.Exact i π) (hex' : Function.Exact i' π') (hπ : Function.Surjective π)
    (hπ' : Function.Surjective π') (hdi : i ∘ₗ dA = dM ∘ₗ i) (hdi' : i' ∘ₗ dA' = dN ∘ₗ i')
    (hdπ : π ∘ₗ dM = dP ∘ₗ π) (hdπ' : π' ∘ₗ dN = dP' ∘ₗ π') (hfi : f ∘ₗ i = i' ∘ₗ fA)
    (hfπ : π' ∘ₗ f = fP ∘ₗ π) (hA : IsHomologyIso dA dA' fA) (hP : IsHomologyIso dP dP' fP) :
    IsHomologyIso dM dN f := by
  have cf : ∀ x, f (dM x) = dN (f x) := fun x => LinearMap.congr_fun hcomm x
  have ci : ∀ x, i (dA x) = dM (i x) := fun x => LinearMap.congr_fun hdi x
  have ci' : ∀ x, i' (dA' x) = dN (i' x) := fun x => LinearMap.congr_fun hdi' x
  have cπ : ∀ x, π (dM x) = dP (π x) := fun x => LinearMap.congr_fun hdπ x
  have cπ' : ∀ x, π' (dN x) = dP' (π' x) := fun x => LinearMap.congr_fun hdπ' x
  have fi : ∀ x, f (i x) = i' (fA x) := fun x => LinearMap.congr_fun hfi x
  have fπ : ∀ x, π' (f x) = fP (π x) := fun x => LinearMap.congr_fun hfπ x
  have sq : ∀ x, dM (dM x) = 0 := fun x => LinearMap.congr_fun hsq x
  have sq' : ∀ x, dN (dN x) = 0 := fun x => LinearMap.congr_fun hsq' x
  refine ⟨hcomm, fun x hx ⟨w, hw⟩ => ?_, fun z hz => ?_⟩
  · obtain ⟨p, hp⟩ := hP.2.1 (π x) (by rw [← cπ, hx, map_zero])
      ⟨π' w, by rw [← cπ', hw, fπ]⟩
    obtain ⟨y, rfl⟩ := hπ p
    obtain ⟨a, ha⟩ := (hex (x - dM y)).1 (by rw [map_sub, cπ, hp, sub_self])
    obtain ⟨p₂, hp₂, q, hq⟩ := hP.2.2 (π' (w - f y)) (by
      rw [← cπ', map_sub, hw, ← cf, ← map_sub, ← ha, fπ, hex.apply_apply_eq_zero, map_zero])
    obtain ⟨b, rfl⟩ := hπ p₂
    obtain ⟨c, rfl⟩ := hπ' q
    obtain ⟨a₂, ha₂⟩ := (hex (dM b)).1 (by rw [cπ, hp₂])
    obtain ⟨e, he⟩ := (hex' (w - f y - f b - dN c)).1 (by
      simp only [map_sub, cπ', hq, fπ] at hq ⊢
      abel)
    obtain ⟨a₃, ha₃⟩ := hA.2.1 (a - a₂)
      (hi (by rw [map_zero, ci, map_sub, ha, ha₂, map_sub, map_sub, hx, sq, sq]; simp))
      ⟨e, hi' (by rw [ci', he, ← fi, map_sub i, ha, ha₂]; simp [sq', cf, hw])⟩
    refine ⟨y + b + i a₃, ?_⟩
    rw [map_add, map_add, ← ci, ha₃, map_sub, ha, ha₂]
    abel
  · obtain ⟨p, hp, q, hq⟩ := hP.2.2 (π' z) (by rw [← cπ', hz, map_zero])
    obtain ⟨b, rfl⟩ := hπ p
    obtain ⟨c, rfl⟩ := hπ' q
    obtain ⟨a₂, ha₂⟩ := (hex (dM b)).1 (by rw [cπ, hp])
    obtain ⟨e, he⟩ := (hex' (z - f b - dN c)).1 (by
      simp only [map_sub, cπ', hq, fπ]
      abel)
    obtain ⟨a₃, ha₃⟩ := hA.2.1 a₂ (hi (by rw [map_zero, ci, ha₂, sq]))
      ⟨-e, hi' (by rw [ci', map_neg, he, ← fi, ha₂]; simp [sq', cf, hz])⟩
    obtain ⟨a₄, ha₄, g, hg⟩ := hA.2.2 (e + fA a₃) (hi' (by
      rw [map_zero, ci', map_add, he, ← fi, map_add, ← cf, ← ci, ha₃, ha₂]
      simp [sq', cf, hz]))
    refine ⟨b - i a₃ + i a₄, ?_, c + i' g, ?_⟩
    · rw [map_add, map_sub, ← ci, ← ci, ha₃, ha₄, ha₂, map_zero, sub_self, add_zero]
    · rw [map_add, ← ci', hg, map_sub, map_add, he, map_add, map_sub, fi, fi]
      abel

end Exact

/-- **Filtration lemma.** Let `F`, `G` be increasing exhaustive filtrations by stable submodules
that start at zero, respected by the chain map `f`, which induces isomorphisms on the homology
of all graded pieces. Then `f` is a quasi-isomorphism. -/
theorem IsHomologyIso.of_filtration (hsq : dM ∘ₗ dM = 0) (hsq' : dN ∘ₗ dN = 0)
    (hcomm : f ∘ₗ dM = dN ∘ₗ f)
    (F : ℕ → Submodule R M) (G : ℕ → Submodule R N) (hF₀ : F 0 = ⊥) (hG₀ : G 0 = ⊥)
    (hFm : Monotone F) (hGm : Monotone G) (hFe : ∀ x, ∃ n, x ∈ F n) (hGe : ∀ x, ∃ n, x ∈ G n)
    (hf : ∀ n, ∀ x ∈ F n, f x ∈ G n)
    (inj : ∀ n, ∀ x ∈ F (n + 1), dM x ∈ F n → ∀ w ∈ G (n + 1), f x - dN w ∈ G n →
      ∃ a ∈ F (n + 1), x - dM a ∈ F n)
    (surj : ∀ n, ∀ z ∈ G (n + 1), dN z ∈ G n →
      ∃ x ∈ F (n + 1), dM x ∈ F n ∧ ∃ c ∈ G (n + 1), z - f x - dN c ∈ G n) :
    IsHomologyIso dM dN f := by
  have cf : ∀ x, f (dM x) = dN (f x) := fun x => LinearMap.congr_fun hcomm x
  have sq : ∀ x, dM (dM x) = 0 := fun x => LinearMap.congr_fun hsq x
  have sq' : ∀ x, dN (dN x) = 0 := fun x => LinearMap.congr_fun hsq' x
  have key : ∀ n, (∀ x ∈ F n, dM x = 0 → ∀ w ∈ G n, dN w = f x → ∃ a ∈ F n, dM a = x) ∧
      ∀ z ∈ G n, dN z = 0 → ∃ x ∈ F n, dM x = 0 ∧ ∃ c ∈ G n, dN c = z - f x := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun x hx _ _ _ _ => ⟨0, zero_mem _, ?_⟩, fun z hz _ =>
        ⟨0, zero_mem _, map_zero _, 0, zero_mem _, ?_⟩⟩
      · rw [hF₀, Submodule.mem_bot] at hx
        simp [hx]
      · rw [hG₀, Submodule.mem_bot] at hz
        simp [hz]
    | succ n ih =>
      refine ⟨fun x hx hdx w hw hfx => ?_, fun z hz hdz => ?_⟩
      · obtain ⟨a, ha, hxa⟩ := inj n x hx (by rw [hdx]; exact zero_mem _) w hw
          (by rw [hfx, sub_self]; exact zero_mem _)
        obtain ⟨b, hb, hdb, c, hc, hwc⟩ := surj n (w - f a) (sub_mem hw (hf _ a ha))
          (by rw [map_sub, ← cf, hfx, ← map_sub]; exact hf n _ hxa)
        obtain ⟨e, he, hde⟩ := ih.1 (x - dM a - dM b) (sub_mem hxa hdb)
          (by simp [sq, hdx]) (w - f a - f b - dN c) hwc (by simp [sq', cf, hfx])
        refine ⟨a + b + e, add_mem (add_mem ha hb) (hFm n.le_succ he), ?_⟩
        rw [map_add, map_add, hde]
        abel
      · obtain ⟨x, hx, hdx, c, hc, hzc⟩ := surj n z hz (by rw [hdz]; exact zero_mem _)
        obtain ⟨e, he, hde⟩ := ih.1 (dM x) hdx (sq x) (-(z - f x - dN c)) (neg_mem hzc)
          (by simp [sq', cf, hdz])
        obtain ⟨x₂, hx₂, hdx₂, c₂, hc₂, hz₂⟩ := ih.2 (z - f x - dN c + f e)
          (add_mem hzc (hf n e he)) (by simp [sq', ← cf, hde, hdz])
        refine ⟨x - e + x₂, add_mem (sub_mem hx (hFm n.le_succ he)) (hFm n.le_succ hx₂),
          by simp [hde, hdx₂], c + c₂, add_mem hc (hGm n.le_succ hc₂), ?_⟩
        rw [map_add, hz₂, map_add, map_sub]
        abel
  refine ⟨hcomm, fun x hx ⟨w, hw⟩ => ?_, fun z hz => ?_⟩
  · obtain ⟨n, hn⟩ := hFe x
    obtain ⟨m, hm⟩ := hGe w
    obtain ⟨a, -, ha⟩ := (key (max n m)).1 x (hFm (le_max_left n m) hn) hx w
      (hGm (le_max_right n m) hm) hw
    exact ⟨a, ha⟩
  · obtain ⟨n, hn⟩ := hGe z
    obtain ⟨x, -, hdx, c, -, hc⟩ := (key n).2 z hn hz
    exact ⟨x, hdx, c, hc⟩

/-- Dividing by a stable submodule without homology is a quasi-isomorphism. -/
theorem isHomologyIso_mkQ (hsq : dM ∘ₗ dM = 0) {W : Submodule R M} (hW : W ≤ W.comap dM)
    (hacyclic : ∀ x ∈ W, dM x = 0 → ∃ a ∈ W, dM a = x) :
    IsHomologyIso dM (W.mapQ W dM hW) W.mkQ := by
  refine ⟨LinearMap.ext fun _ => rfl, fun x hx ⟨w, hw⟩ => ?_,
    fun z hz => ?_⟩
  · obtain ⟨y, rfl⟩ := W.mkQ_surjective w
    obtain ⟨a, ha, hda⟩ := hacyclic (x - dM y) ((Submodule.Quotient.eq W).1 hw.symm)
      (by rw [map_sub, hx, show dM (dM y) = 0 from LinearMap.congr_fun hsq y, sub_zero])
    exact ⟨y + a, by rw [map_add, hda]; abel⟩
  · obtain ⟨y, rfl⟩ := W.mkQ_surjective z
    obtain ⟨a, ha, hda⟩ := hacyclic (dM y) ((Submodule.Quotient.mk_eq_zero W).1 hz)
      (LinearMap.congr_fun hsq y)
    refine ⟨y - a, by rw [map_sub, hda, sub_self], 0, ?_⟩
    rw [map_zero, map_sub, sub_sub_cancel]
    exact ((Submodule.Quotient.mk_eq_zero W).2 ha).symm

end ChainFactorization
