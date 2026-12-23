import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Koszul.Algebra
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.LinearFibre
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Polynomial.Basic

/-!
# A presentation by equations in affine space

Let `A` be semifree over a Noetherian `ℚ`-algebra, with cycles `x₁, …, xₙ` whose classes generate
`H₀`. If the classes of the pairs `(ω, u)` with `d ω = ∑ uᵢ · dxᵢ` are free on finitely many
pairs and the linear complex has no homology above degree one, then `A` is connected by a map
with acyclic linear fibre to the semifree algebra of finitely many equations in affine space.

* `DerivedGeometry.Presentation.exists_koszul_map`: the presentation.
-/

universe u

open CategoryTheory CommDGAlgCat MvPolynomial

namespace DerivedGeometry.Presentation

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} {n : ℕ}
  (x : Fin n → A.zeroCycles)

/-- The cycles with one more, equal to `1`, on renamed polynomials. -/
theorem substitution_snoc (p : MvPolynomial (Fin n) k) :
    substitution (Fin.snoc x 1 : Fin (n + 1) → A.zeroCycles) (rename Fin.castSucc p) =
      substitution x p := by
  simp only [substitution, AlgHom.comp_apply, aeval_rename, Fin.snoc_comp_castSucc]

theorem classMap_snoc (p : MvPolynomial (Fin n) k) :
    classMap (Fin.snoc x 1 : Fin (n + 1) → A.zeroCycles) (rename Fin.castSucc p) =
      classMap x p := by
  simp only [classMap, AlgHom.comp_apply, aeval_rename, Fin.snoc_comp_castSucc]

/-- An ideal equal to a smaller one modulo its square agrees with it after multiplying by an
element congruent to one. -/
theorem exists_mul_mem_span {R : Type u} [CommRing R] {I J : Ideal R} (hI : I.FG)
    (h : I ≤ J ⊔ I ^ 2) : ∃ r, r - 1 ∈ I ∧ ∀ p ∈ I, r * p ∈ J := by
  let q : R →ₗ[R] R ⧸ J := Submodule.mkQ J
  have hN : Submodule.map q I ≤ I • Submodule.map q I := by
    refine (Submodule.map_mono h).trans ?_
    rw [Submodule.map_sup, pow_two, ← smul_eq_mul, Submodule.map_smul'']
    refine sup_le ?_ le_rfl
    rintro _ ⟨p, hp, rfl⟩
    rw [show q p = 0 from (Submodule.Quotient.mk_eq_zero J).2 hp]
    exact zero_mem _
  obtain ⟨r, hr, hr'⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I (Submodule.map q I)
      (Submodule.FG.map q hI) hN
  refine ⟨r, hr, fun p hp => (Submodule.Quotient.mk_eq_zero J).1 ?_⟩
  exact (Submodule.Quotient.mk_smul J r p).trans (hr' _ ⟨p, hp, rfl⟩)

variable [Algebra ℚ k] [IsNoetherianRing k] (G : FreeGenerators A)

/-- **Presentation by equations.** If the classes of pairs are free on `(ωⱼ, uⱼ)` and the linear
complex has no homology above degree one, then a semifree algebra of finitely many equations in
affine space maps to `A` with acyclic linear fibre. -/
theorem exists_koszul_map (hx : Function.Surjective (classMap x)) {m : ℕ}
    (ω : Fin m → G.LinearModule) (hω : ∀ j i, G.degree i ≠ 1 → ω j i = 0)
    (u : Fin m → Fin n → A.zeroHomology)
    (hcycle : ∀ j, G.linearD (ω j) = ∑ i, u j i • G.linearPart (x i).1)
    (hspan : ∀ (z : G.LinearModule) (v : Fin n → A.zeroHomology),
      (∀ i, G.degree i ≠ 1 → z i = 0) → G.linearD z = ∑ i, v i • G.linearPart (x i).1 →
      ∃ (c : Fin m → A.zeroHomology) (η : G.LinearModule), (∀ i, G.degree i ≠ 2 → η i = 0) ∧
        z = ∑ j, c j • ω j + G.linearD η ∧ ∀ i, v i = ∑ j, c j * u j i)
    (hindep : ∀ (c : Fin m → A.zeroHomology) (η : G.LinearModule),
      (∀ i, G.degree i ≠ 2 → η i = 0) → ∑ j, c j • ω j = G.linearD η →
      (∀ i, ∑ j, c j * u j i = 0) → c = 0)
    (hvanish : ∀ d : ℕ, 2 ≤ d → ∀ z : G.LinearModule, (∀ i, G.degree i ≠ d → z i = 0) →
      G.linearD z = 0 → ∃ η : G.LinearModule,
        (∀ i, G.degree i ≠ d + 1 → η i = 0) ∧ z = G.linearD η) :
    ∃ (f : Fin (m + 1) → MvPolynomial (Fin (n + 1)) k) (φ : Koszul.algebra f ⟶ A),
      Function.Bijective (mapZeroHomology φ) ∧
        HasAcyclicLinearFibre φ (Koszul.generators f) := by
  classical
  choose f₀ a₀ ha₀ hf₀ hda₀ hla₀ hpd₀ using
    fun j => exists_equation G x hx (ω j) (hω j) (u j) (hcycle j)
  have hle := ker_le_span_sup_sq G x hx ha₀ hda₀ (fun z v hz hzv => by
    simpa only [hla₀, hpd₀] using hspan z v hz hzv)
  obtain ⟨h, hh, hhI⟩ := exists_mul_mem_span (IsNoetherian.noetherian _) hle
  have hh1 : classMap x h = 1 := by
    rwa [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hh
  obtain ⟨b, hb, hdb⟩ := (G.classZero_eq_zero_iff
    (sub_mem (substitution_mem x h) (SetLike.one_mem_graded A.obj.deg))).1
      (by rw [map_sub, map_one, classZero_substitution, hh1, sub_self])
  let f : Fin (m + 1) → MvPolynomial (Fin (n + 1)) k :=
    Fin.snoc (fun j => rename Fin.castSucc (f₀ j))
      (rename Fin.castSucc h * X (Fin.last n) - 1)
  let x' : Fin (n + 1) → A.zeroCycles := Fin.snoc x 1
  let a : Fin (m + 1) → A.obj.carrier := Fin.snoc a₀ b
  have hlast : substitution x' (X (Fin.last n)) = 1 := by
    rw [substitution_X]; simp [x']
  have hlast' : classMap x' (X (Fin.last n)) = 1 := by
    rw [← classZero_substitution G, hlast, map_one]
  obtain ⟨φ, hφv, hφe⟩ := Koszul.exists_hom f x' a
    (Fin.lastCases (by simpa [a] using hb) fun j => by simpa [a] using ha₀ j)
    (Fin.lastCases
      (by simp [a, f, hdb, hlast, x', substitution_snoc])
      fun j => by simp [a, f, hda₀, x', substitution_snoc])
  let GK := Koszul.generators f
  let π := classMap (Koszul.coordinate f)
  have hπ : ∀ p, mapZeroHomology φ (π p) = classMap x' p := fun p => by
    refine DFunLike.congr_fun (show (mapZeroHomology φ).comp π = classMap x' from
      MvPolynomial.algHom_ext fun i => ?_) p
    rw [AlgHom.comp_apply, ← classZero_substitution GK, ← classZero_map G GK, substitution_X,
      ← classZero_substitution G, substitution_X]
    exact congrArg G.classZero (hφv i)
  have hπf : ∀ j, π (f j) = 0 := fun j => by
    rw [← RingHom.mem_ker, Koszul.ker_classMap]
    exact Ideal.subset_span ⟨j, rfl⟩
  have hπI : ∀ p, classMap x p = 0 → π (rename Fin.castSucc h) * π (rename Fin.castSucc p) = 0 :=
    fun p hp => by
      rw [← map_mul, ← map_mul, ← RingHom.mem_ker]
      refine (Ideal.map_le_iff_le_comap.1 (Ideal.map_le_iff_le_comap.2 ?_) (hhI p hp) :
        h * p ∈ (RingHom.ker π).comap (rename Fin.castSucc))
      refine Ideal.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      simpa [f] using hπf j.castSucc
  have hπlast : π (rename Fin.castSucc h) * π (X (Fin.last n)) = 1 := by
    have := hπf (Fin.last m)
    simpa [f, sub_eq_zero] using this
  have hπh : π (rename Fin.castSucc h) = 1 := by
    have h0 := hπI (h - 1) (by rw [map_sub, map_one, hh1, sub_self])
    rw [map_sub, map_one, map_sub, map_one] at h0
    linear_combination (π (X (Fin.last n))) * h0 -
      (π (rename Fin.castSucc h) - 1) * hπlast
  have hπX : π (X (Fin.last n)) = 1 := by rw [← hπlast, hπh, one_mul]
  have hH : Function.Bijective (mapZeroHomology φ) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun c => ?_⟩
    · obtain ⟨p, rfl⟩ := Koszul.classMap_surjective f c
      let e : MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin n) k :=
        aeval (Fin.snoc X 1)
      have he : π.comp ((rename Fin.castSucc).comp e) = π := MvPolynomial.algHom_ext fun i => by
        induction i using Fin.lastCases with
        | last => simp [e, hπX]
        | cast i => simp [e]
      have hp : classMap x (e p) = 0 := by
        rw [← classMap_snoc x]
        refine Eq.trans ?_ ((hπ p).symm.trans hc)
        refine DFunLike.congr_fun (show (classMap x').comp ((rename Fin.castSucc).comp e) =
          classMap x' from MvPolynomial.algHom_ext fun i => ?_) p
        induction i using Fin.lastCases with
        | last => simp [e, hlast']
        | cast i => simp [e]
      have := hπI _ hp
      rw [hπh, one_mul] at this
      exact (DFunLike.congr_fun he p).symm.trans this
    · obtain ⟨p, rfl⟩ := hx c
      exact ⟨π (rename Fin.castSucc p), (hπ _).trans (classMap_snoc x p)⟩
  refine ⟨f, φ, hH, hasAcyclicLinearFibre_of_linearComplex G GK φ hH
    fun d z y hz hy hdz hzy => ?_⟩
  let F := linearComplexMap G GK φ
  have hFv : ∀ i c, F (Finsupp.single (Koszul.varIndex f i) c) =
      mapZeroHomology φ c • G.linearPart (x' i).1 := fun i c => by
    rw [linearComplexMap_single, hφv]
  have hFe : ∀ j c, F (Finsupp.single (Koszul.eqIndex f j) c) =
      mapZeroHomology φ c • G.linearPart (a j) := fun j c => by
    rw [linearComplexMap_single, hφe]
  have hlp1 : G.linearPart (x' (Fin.last n)).1 = 0 := by simp [x', G.linearPart_one]
  have hsumF : ∀ w : GK.LinearModule, (∀ i, GK.degree i ≠ 0 → w i = 0) →
      F w = ∑ i : Fin n, mapZeroHomology φ (w (Koszul.varIndex f i.castSucc)) •
        G.linearPart (x i).1 := fun w hw => by
    conv_lhs => rw [Koszul.eq_sum_varIndex f hw]
    rw [map_sum, Fin.sum_univ_castSucc, hFv, hlp1, smul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => (hFv _ _).trans (by simp [x'])
  have hpd : ∀ (i : Fin (n + 1)) (j : Fin (m + 1)),
      classMap x' (pderiv i (f j)) =
        Fin.lastCases (motive := fun _ => A.zeroHomology)
          (Fin.lastCases (motive := fun _ => A.zeroHomology) 1
            (fun i => classMap x (pderiv i h)) i)
          (fun j => Fin.lastCases (motive := fun _ => A.zeroHomology) 0 (u j) i) j := by
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        have : pderiv (Fin.last n) (rename Fin.castSucc h) = 0 :=
          pderiv_eq_zero_of_notMem_vars fun hv => by
            obtain ⟨l, -, hl⟩ := Finset.mem_image.1 (vars_rename Fin.castSucc h hv)
            exact absurd hl (Fin.castSucc_lt_last l).ne
        simp [f, this, classMap_snoc, hh1, x']
      | cast j =>
        have : pderiv (Fin.last n) (rename Fin.castSucc (f₀ j)) = 0 :=
          pderiv_eq_zero_of_notMem_vars fun hv => by
            obtain ⟨l, -, hl⟩ := Finset.mem_image.1 (vars_rename Fin.castSucc (f₀ j) hv)
            exact absurd hl (Fin.castSucc_lt_last l).ne
        simp [f, this]
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp [f, pderiv_rename (Fin.castSucc_injective n), classMap_snoc, hlast', x',
          pderiv_X_of_ne (Fin.castSucc_lt_last i).ne']
      | cast j =>
        simp [f, pderiv_rename (Fin.castSucc_injective n), classMap_snoc, hpd₀, x']
  have hcoeff : ∀ (c : Fin (m + 1) → (Koszul.algebra f).zeroHomology) (i : Fin (n + 1)),
      GK.linearD (∑ j, Finsupp.single (Koszul.eqIndex f j) (c j)) (Koszul.varIndex f i) =
        ∑ j, c j * π (pderiv i (f j)) := fun c i => by
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Koszul.linearD_eqIndex, Finsupp.finsetSum_apply,
      Finset.sum_eq_single i (fun l _ hl => Finsupp.single_eq_of_ne
        fun e => hl ((Koszul.varIndex_inj f).1 e).symm) (by simp), Finsupp.single_eq_same]
  rcases d with _ | _ | d
  · -- degree zero: the pairs span
    let v : Fin n → A.zeroHomology := fun i =>
      mapZeroHomology φ (z (Koszul.varIndex f i.castSucc))
    let s := mapZeroHomology φ (z (Koszul.varIndex f (Fin.last n)))
    rw [hsumF z hz] at hzy
    obtain ⟨c, η, hη, hyc, hvc⟩ := hspan (y - s • G.linearPart b)
      (fun i => v i - s * classMap x (pderiv i h))
      (fun i hi => by simp [hy i hi, G.linearPart_apply_eq_zero hb (by exact_mod_cast hi)]) (by
        rw [map_sub, map_smul, ← G.linearPart_d, hdb, map_sub, linearPart_substitution,
          G.linearPart_one, sub_zero, ← hzy, Finset.smul_sum]
        simp [sub_smul, smul_smul, v])
    choose c' hc' using fun j => hH.2 (Fin.lastCases (motive := fun _ => A.zeroHomology) s c j)
    refine ⟨∑ j, Finsupp.single (Koszul.eqIndex f j) (c' j), η, fun i hi => ?_, hη, ?_, ?_⟩
    · rw [Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne fun e => hi
        (e ▸ Koszul.degree_eqIndex f j)
    · refine Finsupp.ext fun i => ?_
      rcases Koszul.index_cases f i with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · refine hH.1 ?_
        rw [hcoeff, map_sum, Fin.sum_univ_castSucc]
        simp only [map_mul, hπ, hpd, hc', Fin.lastCases_last, Fin.lastCases_castSucc]
        induction i using Fin.lastCases with
        | last => simp [s]
        | cast i => simp only [Fin.lastCases_castSucc, ← hvc, v]; ring
      · rw [hz _ (by rw [Koszul.degree_eqIndex]; decide), map_sum, Finsupp.finsetSum_apply]
        refine (Finset.sum_eq_zero fun j' _ => ?_).symm
        rw [Koszul.linearD_eqIndex, Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun l _ =>
          Finsupp.single_eq_of_ne (Koszul.varIndex_ne_eqIndex f l j).symm
    · rw [map_sum, Fin.sum_univ_castSucc]
      show y - (∑ j : Fin m, F (Finsupp.single (Koszul.eqIndex f j.castSucc) (c' j.castSucc)) +
        F (Finsupp.single (Koszul.eqIndex f (Fin.last m)) (c' (Fin.last m)))) = _
      simp only [hFe, hc', Fin.lastCases_last, Fin.lastCases_castSucc, a, Fin.snoc_last,
        Fin.snoc_castSucc, hla₀]
      linear_combination (norm := module) hyc
  · -- degree one: the pairs are independent
    have hz' := Koszul.eq_sum_eqIndex f hz
    let c : Fin (m + 1) → (Koszul.algebra f).zeroHomology := fun j => z (Koszul.eqIndex f j)
    have hd : ∀ i, ∑ j, c j * π (pderiv i (f j)) = 0 := fun i => by
      rw [← hcoeff, ← hz', hdz, Finsupp.zero_apply]
    have hs : mapZeroHomology φ (c (Fin.last m)) = 0 := by
      have := congrArg (mapZeroHomology φ) (hd (Fin.last n))
      simpa [map_sum, hπ, hpd, Fin.sum_univ_castSucc] using this
    have hzc : z = 0 := by
      have hc0 := hindep (fun j => mapZeroHomology φ (c j.castSucc)) y hy (by
        rw [← hzy, hz']
        show _ = F _
        rw [map_sum, Fin.sum_univ_castSucc, hFe, hs, zero_smul, add_zero]
        exact Finset.sum_congr rfl fun j _ => by rw [hFe]; simp [a, hla₀, c]) fun i => by
          have := congrArg (mapZeroHomology φ) (hd i.castSucc)
          simpa [map_sum, hπ, hpd, Fin.sum_univ_castSucc, hs] using this
      rw [hz']
      refine Finset.sum_eq_zero fun j _ => Finsupp.single_eq_zero.2 (hH.1 ?_)
      rw [map_zero]
      induction j using Fin.lastCases with
      | last => exact hs
      | cast j => exact congrFun hc0 j
    subst hzc
    rw [map_zero] at hzy
    obtain ⟨η, hη, hyη⟩ := hvanish 2 le_rfl y hy hzy.symm
    exact ⟨0, η, fun i _ => rfl, hη, (map_zero _).symm, by rw [map_zero, sub_zero, hyη]⟩
  · obtain rfl := Koszul.eq_zero_of_two_le f (by omega) hz
    rw [map_zero] at hzy
    obtain ⟨η, hη, hyη⟩ := hvanish (d + 2 + 1) (by omega) y hy hzy.symm
    exact ⟨0, η, fun i _ => rfl, hη, (map_zero _).symm, by rw [map_zero, sub_zero, hyη]⟩

end DerivedGeometry.Presentation
