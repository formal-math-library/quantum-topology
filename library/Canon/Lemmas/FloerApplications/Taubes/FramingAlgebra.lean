/-
Algebra of framings for the unconditional sign on the hyperboloid.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra

/-!
# Framings of one index, transport by one border, and three relative signs

An injective border of the index of a framing is a framing.  Transport along a family with a
border that frames every map is read from that border at the two ends.  The relative sign of two
borders of one equation is read on an element of the kernel, and a square border followed by
equations alone differs from the equations by the determinant of what is left on its unknowns.

## Main results

* `FarFloer.Taubes.isFraming_of_injective`: the index decides when injectivity suffices.
* `FarFloer.Taubes.transportSign_eq_mul`, `transportSign_of_framing`: transport by one border.
* `FarFloer.Taubes.relSign_one_equation`, `relSign_append_equation`, `relSign_empty`.
-/

open SingularInstanton

noncomputable section

namespace FarFloer.Taubes

universe u v

variable {U : Type u} {T : Type v} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- A border whose extended map is injective frames a map that has a framing of the same index. -/
theorem isFraming_of_injective {D : U → T} (hD : IsLinearMap ℝ fun u : U0 => D u) {b g : Border U T}
    (hg : g.IsFraming D U0 T0 Q0) (hidx : b.n + g.m = g.n + b.m) (hψ : ∀ j, b.ψ j ∈ T0)
    (hQ : ∀ i, (fun u => b.Q u i) ∈ Q0)
    (hadd : ∀ u ∈ U0, ∀ v ∈ U0, b.Q (u + v) = b.Q u + b.Q v)
    (hsmul : ∀ (c : ℝ), ∀ u ∈ U0, b.Q (c • u) = c • b.Q u)
    (hinj : ∀ x : U × (Fin b.m → ℝ), x.1 ∈ U0 → Border.extend D b.ψ b.Q b.M x = 0 → x = 0) :
    b.IsFraming D U0 T0 Q0 := by
  refine ⟨hψ, hQ, hadd, hsmul, fun f hf y => ?_⟩
  let QL : U0 →ₗ[ℝ] Fin b.n → ℝ :=
    { toFun := fun u => b.Q u
      map_add' := fun u v => hadd u u.2 v v.2
      map_smul' := fun c u => hsmul c u u.2 }
  let E₀ : U0 × (Fin b.m → ℝ) →ₗ[ℝ] T × (Fin b.n → ℝ) :=
    LinearMap.prod ((IsLinearMap.mk' _ hD).coprod (Fintype.linearCombination ℝ b.ψ))
      (QL.coprod b.M.mulVecLin)
  have hE₀ : ∀ x, E₀ x = Border.extend D b.ψ b.Q b.M ((x.1 : U), x.2) := fun _ => rfl
  have hker : Function.Injective E₀ := (injective_iff_map_eq_zero _).2 fun x hx => by
    have h := hinj ((x.1 : U), x.2) x.1.2 ((hE₀ x).symm.trans hx)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
  let S : Submodule ℝ T := Submodule.span ℝ (Set.range b.ψ ∪ Set.range g.ψ ∪ {f})
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_singleton f))
  have hS : S ≤ T0 := Submodule.span_le.2 (Set.union_subset (Set.union_subset
    (Set.range_subset_iff.2 hψ) (Set.range_subset_iff.2 hg.1)) (Set.singleton_subset_iff.2 hf))
  let K : Submodule ℝ U0 := S.comap (IsLinearMap.mk' _ hD)
  let incl : K × (Fin b.m → ℝ) →ₗ[ℝ] U0 × (Fin b.m → ℝ) := K.subtype.prodMap LinearMap.id
  let E : K × (Fin b.m → ℝ) →ₗ[ℝ] S × (Fin b.n → ℝ) :=
    LinearMap.prod
      (LinearMap.codRestrict S (LinearMap.fst ℝ _ _ ∘ₗ E₀ ∘ₗ incl) fun x =>
        S.add_mem x.1.2 (show ∑ j, x.2 j • b.ψ j ∈ S from S.sum_mem fun j _ =>
          S.smul_mem _ (Submodule.subset_span (Or.inl (Or.inl ⟨j, rfl⟩)))))
      (LinearMap.snd ℝ _ _ ∘ₗ E₀ ∘ₗ incl)
  have hE : Function.Injective E := fun x x' h => by
    have e : incl x = incl x' :=
      hker (Prod.ext (congrArg (fun w => (w.1 : T)) h :) (congrArg Prod.snd h :))
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  have : FiniteDimensional ℝ (K × (Fin b.m → ℝ)) := FiniteDimensional.of_injective E hE
  have : FiniteDimensional ℝ K :=
    FiniteDimensional.of_injective (LinearMap.inl ℝ K (Fin b.m → ℝ)) LinearMap.inl_injective
  have hdim : Module.finrank ℝ (K × (Fin b.m → ℝ)) = Module.finrank ℝ (S × (Fin b.n → ℝ)) := by
    have h := hg.finrank_eq hD S hS fun j => Submodule.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))
    simp only [Module.finrank_prod, Module.finrank_fin_fun]
    change Module.finrank ℝ K + g.m = _ at h
    omega
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hE
    (⟨f, Submodule.subset_span (Or.inr rfl)⟩, y)
  have hfy : E₀ (incl x) = (f, y) :=
    Prod.ext (congrArg (fun w => (w.1 : T)) hx :) (congrArg Prod.snd hx :)
  refine ⟨(((x.1 : U0) : U), x.2), ⟨(x.1 : U0).2, hfy⟩, fun z hz => ?_⟩
  have e : ((⟨z.1, hz.1⟩, z.2) : U0 × (Fin b.m → ℝ)) = incl x := hker (hz.2.trans hfy.symm)
  exact Prod.ext (congrArg (fun w => (w.1 : U)) e :) (congrArg Prod.snd e :)

/-- A subdivided interval is covered by its pieces. -/
theorem exists_mem_piece {N : ℕ} {r : Fin (N + 2) → ℝ} {t : ℝ}
    (h : t ∈ Set.Icc (r 0) (r (Fin.last (N + 1)))) :
    ∃ i : Fin (N + 1), t ∈ Set.Icc (r i.castSucc) (r i.succ) := by
  by_contra hne
  simp only [Set.mem_Icc, not_exists, not_and, not_le] at hne
  have hall : ∀ i, r i ≤ t := fun i => by
    induction i using Fin.induction with
    | zero => exact h.1
    | succ i hi => exact (hne i hi).le
  have hlast := hne (Fin.last N) (hall _)
  rw [Fin.succ_last] at hlast
  exact hlast.not_ge h.2

/-- The borders of a chain with a non-zero sign all have the index of its ends. -/
theorem index_eq_of_chain {D : ℝ → U → T} {f0 f1 : Border U T} {N : ℕ} {r : Fin (N + 2) → ℝ}
    {g : Fin (N + 1) → Border U T}
    (hs : relSign (D 0) (U0 : Set U) T0 Q0 f0 (g 0) *
        (∏ i : Fin N,
          relSign (D (r i.succ.castSucc)) (U0 : Set U) T0 Q0 (g i.castSucc) (g i.succ)) *
        relSign (D 1) (U0 : Set U) T0 Q0 (g (Fin.last N)) f1 ≠ 0) (i : Fin (N + 1)) :
    (g i).n + f0.m = f0.n + (g i).m := by
  rw [mul_ne_zero_iff, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hs
  induction i using Fin.induction with
  | zero => have := (isFraming_of_relSign_ne_zero hs.1.1).2.2; omega
  | succ k hk =>
    have := (isFraming_of_relSign_ne_zero (hs.1.2 k (Finset.mem_univ k))).2.2
    omega

/-- A transport with a sign gives every map of the family a framing of the index of its ends. -/
theorem exists_framing_of_transportSign {D : ℝ → U → T} {f0 f1 : Border U T} {s : ℤ}
    (h : TransportSign D (U0 : Set U) T0 Q0 f0 f1 s) (hs : s ≠ 0) :
    f1.n + f0.m = f0.n + f1.m ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ g : Border U T, g.IsFraming (D t) U0 T0 Q0 ∧ g.n + f0.m = f0.n + g.m := by
  refine ⟨(h.index_eq hs).symm, fun t ht => ?_⟩
  obtain ⟨-, N, r, g, h0, h1, -, hfr, -, rfl⟩ := h
  obtain ⟨i, hi⟩ : ∃ i : Fin (N + 1), t ∈ Set.Icc (r i.castSucc) (r i.succ) :=
    exists_mem_piece (by rwa [h0, h1])
  exact ⟨g i, hfr i t hi, index_eq_of_chain hs i⟩

/-- Transport is computed by one border that frames every map of the family. -/
theorem transportSign_eq_mul {D : ℝ → U → T}
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D t u) {f0 f1 G : Border U T} {s : ℤ}
    (h : TransportSign D (U0 : Set U) T0 Q0 f0 f1 s) (hs : s ≠ 0)
    (hidx : G.n + f0.m = f0.n + G.m)
    (hG : ∀ t ∈ Set.Icc (0 : ℝ) 1, G.IsFraming (D t) U0 T0 Q0) :
    s = relSign (D 0) (U0 : Set U) T0 Q0 f0 G * relSign (D 1) (U0 : Set U) T0 Q0 G f1 := by
  have hend := (h.index_eq hs).symm
  obtain ⟨-, N, r, g, h0, h1, hm, hfr, hc, rfl⟩ := h
  have hi := index_eq_of_chain hs
  rw [mul_ne_zero_iff, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hs
  obtain ⟨hA, -, -⟩ := isFraming_of_relSign_ne_zero hs.1.1
  obtain ⟨-, hB, -⟩ := isFraming_of_relSign_ne_zero hs.2
  have hr := mem_Icc_of_subdivision h0 h1 hm
  have hsub : ∀ i : Fin (N + 1), ∀ t ∈ Set.Icc (r i.castSucc) (r i.succ),
      t ∈ Set.Icc (0 : ℝ) 1 := fun i t ht => ⟨(hr _).1.trans ht.1, ht.2.trans (hr _).2⟩
  have hle : ∀ i : Fin (N + 1), r i.castSucc ≤ r i.succ := fun i =>
    (hm i.castSucc_lt_succ).le
  let a : Fin (N + 1) → ℤ := fun i =>
    relSign (D (r i.castSucc)) (U0 : Set U) T0 Q0 G (g i)
  have ha : ∀ i, ∀ t ∈ Set.Icc (r i.castSucc) (r i.succ),
      relSign (D t) (U0 : Set U) T0 Q0 G (g i) = a i := fun i t ht =>
    relSign_eq_of_continuousOn (fun x hx => hD x (hsub i x hx))
      (fun x hx => hG x (hsub i x hx)) (hfr i) (by have := hi i; omega) (hc i) ht
      ⟨le_rfl, hle i⟩
  have hsq : ∀ i, a i * a i = 1 := fun i =>
    Int.isUnit_mul_self (isUnit_relSign (hD _ (hr _)) (hG _ (hr _)) (hfr i _ ⟨le_rfl, hle i⟩))
  have e0 : relSign (D 0) (U0 : Set U) T0 Q0 f0 (g 0) =
      relSign (D 0) (U0 : Set U) T0 Q0 f0 G * a 0 := by
    have hmem : (0 : ℝ) ∈ Set.Icc (r (Fin.castSucc 0)) (r (Fin.succ 0)) :=
      ⟨by simp [h0], (hr _).1⟩
    rw [← ha 0 0 hmem, relSign_mul (hD 0 ⟨le_rfl, zero_le_one⟩) hA (hG 0 ⟨le_rfl, zero_le_one⟩)
      (hfr 0 0 hmem) hidx.symm (by have := hi 0; omega)]
  have e1 : relSign (D 1) (U0 : Set U) T0 Q0 (g (Fin.last N)) f1 =
      a (Fin.last N) * relSign (D 1) (U0 : Set U) T0 Q0 G f1 := by
    have hmem : (1 : ℝ) ∈ Set.Icc (r (Fin.last N).castSucc) (r (Fin.last N).succ) :=
      ⟨(hr _).2, by simp [h1]⟩
    have hl := hi (Fin.last N)
    rw [← ha _ 1 hmem, relSign_comm (f := G) (g := g (Fin.last N)) (hD 1 ⟨zero_le_one, le_rfl⟩),
      relSign_mul (hD 1 ⟨zero_le_one, le_rfl⟩) (hfr _ 1 hmem) (hG 1 ⟨zero_le_one, le_rfl⟩) hB
        (by omega) (by omega)]
  have ek : ∀ k : Fin N,
      relSign (D (r k.succ.castSucc)) (U0 : Set U) T0 Q0 (g k.castSucc) (g k.succ) =
        a k.castSucc * a k.succ := fun k => by
    have m1 : r k.succ.castSucc ∈ Set.Icc (r k.castSucc.castSucc) (r k.castSucc.succ) :=
      ⟨hle k.castSucc, le_rfl⟩
    have hk := hi k.castSucc
    have hk' := hi k.succ
    rw [← ha k.castSucc _ m1, show a k.succ = relSign (D (r k.succ.castSucc)) (U0 : Set U) T0 Q0 G
        (g k.succ) from rfl, relSign_comm (f := G) (g := g k.castSucc) (hD _ (hr _)),
      relSign_mul (hD _ (hr _)) (hfr _ _ m1) (hG _ (hr _)) (hfr k.succ _ ⟨le_rfl, hle _⟩)
        (by omega) (by omega)]
  have htel : ∀ (n : ℕ) (a : Fin (n + 1) → ℤ), (∀ i, a i * a i = 1) →
      ∏ i : Fin n, a i.castSucc * a i.succ = a 0 * a (Fin.last n) := fun n => by
    induction n with
    | zero => intro a ha; simpa using (ha 0).symm
    | succ n ih =>
      intro a ha
      rw [Fin.prod_univ_castSucc]
      have h2 := ih (fun i => a i.castSucc) fun i => ha _
      simp only [Fin.succ_castSucc] at h2 ⊢
      rw [h2, Fin.castSucc_zero, Fin.succ_last]
      linear_combination (a 0 * a (Fin.last (n + 1))) * ha (Fin.last n).castSucc
  rw [e0, e1, Finset.prod_congr rfl fun k _ => ek k, htel N a hsq]
  linear_combination (relSign (D 0) (U0 : Set U) T0 Q0 f0 G *
    relSign (D 1) (U0 : Set U) T0 Q0 G f1) * ((a (Fin.last N) * a (Fin.last N)) * hsq 0 +
      hsq (Fin.last N))

/-- One border that frames every map, with continuous solutions, transports. -/
theorem transportSign_of_framing {D : ℝ → U → T}
    (hlin : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsLinearOn (D t) (U0 : Set U) T0) {f0 f1 G : Border U T}
    (hG : ∀ t ∈ Set.Icc (0 : ℝ) 1, G.IsFraming (D t) U0 T0 Q0)
    (hc : ∀ f ∈ T0, ∀ y : Fin G.n → ℝ,
      ContinuousOn (fun t => (Border.solve (D t) U0 G.ψ G.Q G.M (f, y)).2) (Set.Icc 0 1) ∧
        ∀ q ∈ Q0, ContinuousOn (fun t => q (Border.solve (D t) U0 G.ψ G.Q G.M (f, y)).1)
          (Set.Icc 0 1)) :
    TransportSign D (U0 : Set U) T0 Q0 f0 f1
      (relSign (D 0) (U0 : Set U) T0 Q0 f0 G * relSign (D 1) (U0 : Set U) T0 Q0 G f1) := by
  refine ⟨hlin, 0, ![0, 1], fun _ => G, rfl, rfl,
    Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp, fun i t ht => ?_,
    fun i f hf y => ?_, by simp⟩
  · fin_cases i
    exact hG t (by simpa using ht)
  · fin_cases i
    simpa using hc f hf y

variable {D : U → T}

/-- Two borders of one equation are compared on an element of the kernel. -/
theorem relSign_one_equation (hD : IsLinearMap ℝ fun u : U0 => D u) {b b' : Border U T}
    (hb : b.IsFraming D U0 T0 Q0) (hb' : b'.IsFraming D U0 T0 Q0) (hm : b.m = 0 ∧ b.n = 1)
    (hm' : b'.m = 0 ∧ b'.n = 1) {k : U} (hk : k ∈ U0) (hDk : D k = 0) (hk0 : k ≠ 0) (i : Fin b.n)
    (i' : Fin b'.n) :
    relSign D (U0 : Set U) T0 Q0 b b' = SignType.sign (b.Q k i * b'.Q k i') := by
  obtain ⟨m, n, ψ, Q, N⟩ := b
  obtain ⟨m', n', ψ', Q', N'⟩ := b'
  obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 1 := hm
  obtain ⟨rfl, rfl⟩ : m' = 0 ∧ n' = 1 := hm'
  change Fin 1 at i
  change Fin 1 at i'
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : i' = 0 := Subsingleton.elim _ _
  change _ = ((SignType.sign (Q k 0 * Q' k 0) : SignType) : ℤ)
  have hne : Q' k 0 ≠ 0 := fun h0 => hk0 <| by
    have hq : Q' 0 = 0 := hb'.Q_zero U0.zero_mem
    have e := (hb'.2.2.2.2 0 T0.zero_mem 0).unique (y₁ := (k, 0)) (y₂ := (0, 0))
      ⟨hk, Prod.ext (by simp [Border.extend, hDk]) (funext fun j => by
        obtain rfl : j = 0 := Subsingleton.elim _ _
        change Q' k 0 + N'.mulVec 0 0 = 0
        simp [h0])⟩
      ⟨U0.zero_mem, Prod.ext (by simpa [Border.extend] using hD.map_zero) (funext fun j => by
        change Q' 0 j + N'.mulVec 0 j = 0
        simp [hq])⟩
    exact congrArg Prod.fst e
  have hr : (Q' k 0)⁻¹ * Q' k 0 = 1 := inv_mul_cancel₀ hne
  set r : ℝ := (Q' k 0)⁻¹ with hrdef
  have hQ : Q (r • k) 0 = r * Q k 0 := congrFun (hb.2.2.2.1 r k hk) 0
  have hQ' : Q' (r • k) = Pi.single 0 1 := by
    funext j
    rw [Subsingleton.elim j 0, Pi.single_eq_same]
    exact (congrFun (hb'.2.2.2.1 r k hk) 0).trans hr
  have hDr : D (r • k) = 0 := by
    have e := hD.map_smul r ⟨k, hk⟩
    simpa [hDk] using e
  have hsolve : Border.solve D (U0 : Set U) ψ' Q' N' (0, Pi.single 0 1) = (r • k, 0) :=
    Border.solve_eq (hb'.2.2.2.2 0 T0.zero_mem _) ⟨U0.smul_mem r hk, Prod.ext
      (by simp [Border.extend, hDr]) (show Q' (r • k) + N'.mulVec _ = _ by simp [hQ'])⟩
  rw [FloerAnalysis.Orientation.relSign_eq_sign_compMatrix hD hb hb']
  have : Subsingleton (Fin 0 ⊕ Fin 1) := ⟨fun x y => by
    rcases x with j | j <;> rcases y with l | l
    all_goals first | exact j.elim0 | exact l.elim0 | rw [Subsingleton.elim j l]⟩
  rw [Matrix.det_eq_elem_of_subsingleton _ (Sum.inr 0)]
  simp only [Border.compMatrix, Matrix.of_apply, Sum.elim_inr, hsolve, Matrix.one_apply_eq,
    Pi.sub_apply, hQ, hQ', Pi.single_eq_same, Matrix.mulVec_zero, add_zero, add_sub_cancel]
  rw [show r * Q k 0 = r ^ 2 * (Q k 0 * Q' k 0) by linear_combination (-(r * Q k 0)) * hr,
    sign_mul, sign_pos (by rw [hrdef]; positivity : (0 : ℝ) < r ^ 2), one_mul]

/-- The relative sign of two framings does not depend on the admitted forms. -/
theorem relSign_eq_univ {f g : Border U T} (hf : f.IsFraming D U0 T0 Q0)
    (hg : g.IsFraming D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0 f g = relSign D (U0 : Set U) T0 Set.univ f g := by
  by_cases hi : f.n + g.m = g.n + f.m
  · rw [relSign, relSign, if_pos ⟨hf, hg, hi⟩,
      if_pos ⟨⟨hf.1, fun _ => trivial, hf.2.2⟩, ⟨hg.1, fun _ => trivial, hg.2.2⟩, hi⟩]
  · rw [relSign, relSign, if_neg fun h => hi h.2.2, if_neg fun h => hi h.2.2]

/-- A square border followed by equations alone, against those equations. -/
theorem relSign_square_append (hD : IsLinearMap ℝ fun u : U0 => D u) {A n : ℕ}
    (hA : Even (A * n)) {ψ : Fin A → T} {Q : U → Fin A → ℝ} {M : Matrix (Fin A) (Fin A) ℝ}
    {q : U → Fin n → ℝ}
    (hE : Border.IsFraming (⟨0, n, Fin.elim0, q, 0⟩ : Border U T) D U0 T0 Q0)
    (hcE : (Border.append (⟨A, A, ψ, Q, M⟩ : Border U T) ⟨0, n, Fin.elim0, q, 0⟩).IsFraming
      D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0
        (Border.append (⟨A, A, ψ, Q, M⟩ : Border U T) ⟨0, n, Fin.elim0, q, 0⟩)
        ⟨0, n, Fin.elim0, q, 0⟩ =
      SignType.sign (M - Matrix.of fun i j => Q (Border.solve D (U0 : Set U) Fin.elim0 q
        (0 : Matrix (Fin n) (Fin 0) ℝ) (ψ j, 0)).1 i).det := by
  rw [relSign_eq_univ hcE hE]
  replace hcE : (Border.append (⟨A, A, ψ, Q, M⟩ : Border U T) ⟨0, n, Fin.elim0, q, 0⟩).IsFraming
      D U0 T0 Set.univ := ⟨hcE.1, fun _ => trivial, hcE.2.2⟩
  replace hE : Border.IsFraming (⟨0, n, Fin.elim0, q, 0⟩ : Border U T) D U0 T0 Set.univ :=
    ⟨hE.1, fun _ => trivial, hE.2.2⟩
  let c : Border U T := ⟨0, n, Fin.elim0, q, 0⟩
  let f : Border U T := ⟨A, A, ψ, Q, M⟩
  let g : Border U T := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩
  have hcg : c.append g = c := by
    refine congrArg (fun z => (⟨0, n, z⟩ : Border U T)) (Prod.ext (funext fun j => j.elim0)
      (Prod.ext (funext fun u => funext fun i => ?_) (Matrix.ext fun i j => j.elim0)))
    induction i using Fin.addCases with
    | left i => exact Fin.append_left (q u) (fun i => Fin.elim0 i) i
    | right i => exact i.elim0
  have hg : (c.append g).IsFraming D U0 T0 Set.univ := hcg.symm ▸ hE
  have hcf := (FloerAnalysis.Orientation.relSign_append_comm hD (f := c) (c := f) hcE).1
  obtain ⟨-, hswap⟩ := FloerAnalysis.Orientation.relSign_append_comm hD (f := f) (c := c) hcf
  have hsign : relSign D (U0 : Set U) T0 Set.univ (f.append c) (c.append f) = 1 := by
    rw [hswap, show f.m * c.m + f.n * c.n = A * n by simp [f, c], hA.neg_one_pow]
  rw [← FloerAnalysis.Orientation.relSign_trans hD (k := c) hcE hcf hE, hsign, one_mul]
  have key := FloerAnalysis.Orientation.relSign_append_left_eq_minor hD (Set.mem_univ _) hcf hg
    (μ := A) (ν := A) (a := 0) (b := A) rfl rfl (zero_add A).symm (zero_add A).symm
  rw [hcg] at key
  rw [key]
  refine congrArg (fun a : ℝ => (SignType.sign a : ℤ)) ?_
  -- the bordered equation of the equations alone, with the identity before it
  have hgs := FloerAnalysis.Orientation.stabilise_eq_pad' g (zero_add A).symm (zero_add A).symm ▸
    FloerAnalysis.Orientation.isFraming_stabilise_append (Set.mem_univ _)
      (FloerAnalysis.Orientation.relSign_append_comm hD (f := g) (c := c) hg).1 A
  have p1 : f.padψ A = ψ := funext fun j => dif_pos j.isLt
  have p2 : f.padQ A = Q := funext fun u => funext fun i => dif_pos i.isLt
  have p3 : f.padM A A = M :=
    Matrix.ext fun i j => (dif_pos i.isLt).trans (dif_pos j.isLt)
  have q1 : g.padψ A = 0 := funext fun j => dif_neg (Nat.not_lt_zero _)
  have q2 : g.padQ A = fun _ => 0 := funext fun u => funext fun i => dif_neg (Nat.not_lt_zero _)
  have q3 : g.padM A A = 1 := Matrix.ext fun i j => by
    rw [Border.padM, Matrix.of_apply, dif_neg (show ¬ ((i : ℕ) < g.n) from Nat.not_lt_zero _),
      Matrix.one_apply]
    exact if_congr ⟨fun h => Fin.ext h.2, fun h => ⟨Nat.zero_le _, congrArg Fin.val h⟩⟩ rfl rfl
  rw [p1, p2, p3, q1, q2, q3]
  rw [q1, q2, q3] at hgs
  let G : Border U T := Border.append ⟨A, A, 0, fun _ => 0, 1⟩ c
  have hsol : ∀ (w : T) (p : Fin A → ℝ), w ∈ T0 →
      Border.solve D (U0 : Set U) G.ψ G.Q G.M (w, Fin.append p 0) =
        ((Border.solve D (U0 : Set U) Fin.elim0 q (0 : Matrix (Fin n) (Fin 0) ℝ) (w, 0)).1,
          Fin.append p Fin.elim0) := fun w p hw => by
    obtain ⟨hu, hx⟩ := Border.solve_spec (hE.2.2.2.2 w hw 0).exists
    refine Border.solve_eq (hgs.2.2.2.2 w hw (Fin.append p 0)) ⟨hu, ?_⟩
    have h1 := congrArg Prod.fst hx
    have h2 := congrArg Prod.snd hx
    simp [Border.extend, Border.ψ, Border.Q, Border.M] at h1 h2
    refine Prod.ext ?_ (funext fun i => ?_)
    · simpa [Border.extend, Border.ψ, G, c, Border.append, Fin.sum_univ_add] using h1
    · show Fin.append (0 : Fin A → ℝ) (q _) i +
        ∑ x : Fin (A + 0), G.M i x * Fin.append p Fin.elim0 x = Fin.append p 0 i
      rw [Fin.sum_univ_add]
      induction i using Fin.addCases <;>
        simp [-Fin.castAdd_zero, G, c, Border.M, Border.append, Matrix.one_apply, h2]
  have h00 : Border.solve D (U0 : Set U) Fin.elim0 q (0 : Matrix (Fin n) (Fin 0) ℝ) (0, 0) = 0 := by
    refine Border.solve_eq (hE.2.2.2.2 0 T0.zero_mem 0) ⟨U0.zero_mem, ?_⟩
    have hq : q 0 = 0 := hE.Q_zero U0.zero_mem
    have hD0 : D 0 = 0 := hD.map_zero
    exact Prod.ext (by simp [Border.extend, hD0]) (by simp [Border.extend]; exact hq)
  have hQ0 : Q 0 = 0 := funext fun i =>
    (Fin.append_left (Q 0) (q 0) i).symm.trans
      (congrFun (hcE.Q_zero U0.zero_mem) (Fin.castAdd n i) :)
  have hψ : ∀ j, ψ j ∈ T0 := fun j => by
    simpa [Border.ψ, Border.append] using hcE.1 (Fin.castAdd 0 j)
  have hc0 : ∀ x : Fin A, Fin.castAdd c.m x = x := fun _ => rfl
  have hblock : FloerAnalysis.Orientation.appendMinor D (U0 : Set U) ψ 0 Q (fun _ => 0) M 1 c =
      Matrix.fromBlocks 1 1 (Matrix.of fun i j => Q (Border.solve D (U0 : Set U) Fin.elim0 q
        (0 : Matrix (Fin n) (Fin 0) ℝ) (ψ j, 0)).1 i) M := by
    ext l k
    rcases k with j | i
    · have e : (0 : Fin (A + n) → ℝ) = Fin.append (0 : Fin A → ℝ) 0 := by
        funext x; induction x using Fin.addCases <;> simp
      simp only [FloerAnalysis.Orientation.appendMinor, Matrix.of_apply, Sum.elim_inl,
        Pi.zero_apply, sub_zero]
      erw [show Border.solve D (U0 : Set U) G.ψ G.Q G.M (ψ j, (0 : Fin (A + n) → ℝ)) = _ from
        e ▸ hsol (ψ j) 0 (hψ j)]
      rcases l with j' | i' <;> simp [Matrix.one_apply, Matrix.mulVec, dotProduct]
    · simp only [FloerAnalysis.Orientation.appendMinor, Matrix.of_apply, Sum.elim_inr]
      erw [show Border.solve D (U0 : Set U) G.ψ G.Q G.M ((0 : T), Fin.append (Pi.single i 1) 0) = _
        from hsol 0 (Pi.single i 1) T0.zero_mem]
      rcases l with j' | i' <;>
        simp [Matrix.one_apply, h00, hQ0, hc0, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hblock, Matrix.det_fromBlocks_one₁₁, Matrix.mul_one]

/-- A border of even index zero followed by one equation, against the equation alone. -/
theorem relSign_append_equation (hD : IsLinearMap ℝ fun u : U0 => D u) {A : ℕ} (hA : Even A)
    {ψ : Fin A → T} {Q : U → Fin A → ℝ} {M : Matrix (Fin A) (Fin A) ℝ} {q : U → Fin 1 → ℝ}
    (hE : Border.IsFraming (⟨0, 1, Fin.elim0, q, 0⟩ : Border U T) D U0 T0 Q0)
    (hcE : (Border.append (⟨A, A, ψ, Q, M⟩ : Border U T) ⟨0, 1, Fin.elim0, q, 0⟩).IsFraming
      D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0
        (Border.append (⟨A, A, ψ, Q, M⟩ : Border U T) ⟨0, 1, Fin.elim0, q, 0⟩)
        ⟨0, 1, Fin.elim0, q, 0⟩ =
      SignType.sign (M - Matrix.of fun i j => Q (Border.solve D (U0 : Set U) Fin.elim0 q
        (0 : Matrix (Fin 1) (Fin 0) ℝ) (ψ j, 0)).1 i).det :=
  relSign_square_append hD ((mul_one A).symm ▸ hA) hE hcE

/-- The same for a bijective map and the empty border. -/
theorem relSign_empty (hD : IsLinearMap ℝ fun u : U0 => D u) {A : ℕ}
    {ψ : Fin A → T} {Q : U → Fin A → ℝ} {M : Matrix (Fin A) (Fin A) ℝ} {q : U → Fin 0 → ℝ}
    (hE : Border.IsFraming (⟨0, 0, Fin.elim0, q, 0⟩ : Border U T) D U0 T0 Q0)
    (hc : Border.IsFraming (⟨A, A, ψ, Q, M⟩ : Border U T) D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0 (⟨A, A, ψ, Q, M⟩ : Border U T) ⟨0, 0, Fin.elim0, q, 0⟩ =
      SignType.sign (M - Matrix.of fun i j => Q (Border.solve D (U0 : Set U) Fin.elim0 q
        (0 : Matrix (Fin 0) (Fin 0) ℝ) (ψ j, 0)).1 i).det := by
  have e : Border.append (⟨A, A, ψ, Q, M⟩ : Border U T) ⟨0, 0, Fin.elim0, q, 0⟩ =
      ⟨A, A, ψ, Q, M⟩ := by
    refine congrArg (fun z => (⟨A, A, z⟩ : Border U T)) (Prod.ext (funext fun j => ?_)
      (Prod.ext (funext fun u => funext fun i => ?_) (Matrix.ext fun i j => ?_)))
    · induction j using Fin.addCases with
      | left j => exact Fin.append_left ψ (fun j => Fin.elim0 j) j
      | right j => exact j.elim0
    · induction i using Fin.addCases with
      | left i => exact Fin.append_left (Q u) (q u) i
      | right i => exact i.elim0
    · induction i using Fin.addCases with
      | right i => exact i.elim0
      | left i =>
        induction j using Fin.addCases with
        | left j =>
          simp only [Matrix.of_apply, Fin.addCases_left]
          rfl
        | right j => exact j.elim0
  have h := relSign_square_append hD (n := 0) (by simp) hE (e.symm ▸ hc)
  rwa [e] at h

end FarFloer.Taubes

end
