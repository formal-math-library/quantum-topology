/-
The crossing correspondence in an adapted pair of charts.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Equations.CrossGraph
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapDivisor
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Cover

/-!
# The equation of a cap is regular on the ring of a crossing elsewhere

Over the chart of a word `w` and, for the other chain, that chart or the one of `w` with different
letters at `b`, `b + 1` exchanged, the ring of the crossing at `b` is that of the hypersurface
`l r = 0` in one more variable, with `l` linear in it and `r` the equation of the cap at `b`.  As
every pair related by a crossing lies near each point in such charts, the equation of the cap at
another place is regular on the ring of the crossing over any intersections of stack charts, as a
module over the ring of either factor.

## Main results

* `CautisKamnitzer.exists_isLocusRing_crossChart`: the hypersurface.
* `CautisKamnitzer.isSMulRegular_crossRel`: the regularity.
-/

noncomputable section

namespace CautisKamnitzer

open Chain Submodule
open MvPolynomial (X C rename supported IsLinearIn)

variable {N n a b : ℕ} {w w' : ℕ → Fin 2}

/-- Polynomials of the coordinates of the first chain as polynomials in one more variable. -/
abbrev withOne : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Unit) ℂ :=
  rename Sum.inl

/-- A ring of a crossing is that of a hypersurface when all coordinates of the other chain but that
at `b` are polynomials in those of the first. -/
theorem exists_isLocusRing_of_crossGraph (hn : n ≤ N) (hb : b < n)
    {L L₁ : Chain (MvPolynomial (Fin n) ℂ) N n} (hL : IsStackUniversal w hn L)
    (hL₁ : IsStackUniversal w' hn L₁) (c : Fin n → MvPolynomial (Fin n) ℂ)
    (f : MvPolynomial (Fin n ⊕ Unit) ℂ)
    (hgraph : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ ψ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A),
      CrossRel b (L.map φ.toRingHom) (L₁.map ψ.toRingHom) ↔
        (∀ k : Fin n, (k : ℕ) ≠ b → ψ (X k) = φ (c k)) ∧
          MvPolynomial.aeval (Sum.elim (fun k => φ (X k)) fun _ => ψ (X ⟨b, hb⟩)) f = 0) :
    ∃ K : Chain (MvPolynomial (Fin n ⊕ Unit) ℂ ⧸ Ideal.span {f}) N n,
      IsLocusRing (fun C _ M M' => CrossRel b (A := C) M M') {stackFrame w' hn} {stackFrame w hn} K
        (L.map ((Ideal.Quotient.mkₐ ℂ _).comp withOne).toRingHom) := by
  let mk : MvPolynomial (Fin n ⊕ Unit) ℂ →ₐ[ℂ] _ := Ideal.Quotient.mkₐ ℂ (Ideal.span {f})
  let y : Fin n → MvPolynomial (Fin n ⊕ Unit) ℂ := fun k =>
    if (k : ℕ) = b then X (Sum.inr ()) else withOne (c k)
  let ψ₀ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Unit) ℂ := MvPolynomial.aeval y
  have hy (k : Fin n) : ψ₀ (X k) = y k := MvPolynomial.aeval_X y k
  have hb' : ψ₀ (X ⟨b, hb⟩) = X (Sum.inr ()) := (hy _).trans (if_pos rfl)
  refine ⟨L₁.map (mk.comp ψ₀).toRingHom, fun s hs => Finset.mem_singleton.1 hs ▸ hL₁.1.map _,
    fun t ht => Finset.mem_singleton.1 ht ▸ hL.1.map _, CrossRel.symm
      ((hgraph _ _ _).2 ⟨fun k hk => ?_, ?_⟩), fun A _ _ K' L' hK' hL' h => ?_⟩
  · show mk (ψ₀ (X k)) = mk (withOne (c k))
    rw [hy, show y k = _ from if_neg hk]
  · rw [show MvPolynomial.aeval (Sum.elim (fun k => mk.comp withOne (X k))
        fun _ => mk.comp ψ₀ (X ⟨b, hb⟩)) = mk from MvPolynomial.algHom_ext fun i => by
      rcases i with k | u
      · simp [withOne]
      · simp [hb']]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self f)
  obtain ⟨φ, hφ, hφu⟩ := hL.2 A L' (hL' _ (Finset.mem_singleton_self _))
  obtain ⟨ψ, hψ, hψu⟩ := hL₁.2 A K' (hK' _ (Finset.mem_singleton_self _))
  obtain ⟨hc, hf⟩ := (hgraph A φ ψ).1 (by rw [hφ, hψ]; exact h.symm)
  let θ₀ : MvPolynomial (Fin n ⊕ Unit) ℂ →ₐ[ℂ] A :=
    MvPolynomial.aeval (Sum.elim (fun k => φ (X k)) fun _ => ψ (X ⟨b, hb⟩))
  let θ := Ideal.Quotient.liftₐ (Ideal.span {f}) θ₀ fun p hp => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    rw [map_mul, show θ₀ f = 0 from hf, mul_zero]
  have hθφ : θ₀.comp withOne = φ := MvPolynomial.algHom_ext fun k => by simp [θ₀, withOne]
  have hθψ : θ₀.comp ψ₀ = ψ := MvPolynomial.algHom_ext fun k => by
    show θ₀ (ψ₀ (X k)) = ψ (X k)
    rw [hy]
    rcases eq_or_ne (k : ℕ) b with hk | hk
    · obtain rfl : k = ⟨b, hb⟩ := Fin.ext hk
      simp [y, θ₀]
    · rw [show y k = _ from if_neg hk, hc k hk]
      exact DFunLike.congr_fun hθφ (c k)
  have hcomp (Q : Chain (MvPolynomial (Fin n) ℂ) N n)
      (ι : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Unit) ℂ)
      (ξ : (MvPolynomial (Fin n ⊕ Unit) ℂ ⧸ Ideal.span {f}) →ₐ[ℂ] A) :
      (Q.map (mk.comp ι).toRingHom).map ξ.toRingHom = Q.map ((ξ.comp mk).comp ι).toRingHom :=
    Q.map_map _ _
  have hθ : θ.comp mk = θ₀ := AlgHom.ext fun _ => rfl
  refine ⟨θ, ⟨?_, ?_⟩, fun θ' ⟨hK, hL''⟩ => Ideal.Quotient.algHom_ext ℂ ?_⟩
  · exact (hcomp L₁ ψ₀ θ).trans (by rw [hθ, hθψ, hψ])
  · exact (hcomp L withOne θ).trans (by rw [hθ, hθφ, hφ])
  · have e₁ : (θ'.comp mk).comp ψ₀ = θ₀.comp ψ₀ :=
      (hψu ((θ'.comp mk).comp ψ₀) ((hcomp L₁ ψ₀ θ').symm.trans hK)).trans hθψ.symm
    have e₂ : (θ'.comp mk).comp withOne = θ₀.comp withOne :=
      (hφu ((θ'.comp mk).comp withOne) ((hcomp L withOne θ').symm.trans hL'')).trans hθφ.symm
    refine MvPolynomial.algHom_ext fun i => ?_
    rcases i with k | u
    · show θ' (mk (X (Sum.inl k))) = θ₀ (X (Sum.inl k))
      simpa [withOne] using DFunLike.congr_fun e₂ (X k)
    · show θ' (mk (X (Sum.inr ()))) = θ₀ (X (Sum.inr ()))
      simpa [hb'] using DFunLike.congr_fun e₁ (X ⟨b, hb⟩)

variable {L : Chain (MvPolynomial (Fin n) ℂ) N n}

/-- **The ring of a crossing in adapted charts** is a hypersurface `l r = 0` in one more variable,
`l` being linear in it and free of the coordinates other than those at `b`. -/
theorem exists_isLocusRing_crossChart (hn : n ≤ N) (hb : b + 2 ≤ n) (hL : IsStackUniversal w hn L)
    (hX : ∀ i : Fin n, IsStepCoord w (i.2.trans_le hn) L (X i))
    (hw : w' = w ∨ IsLetterSwap b w w')
    {M : Matrix (Fin 2 × Fin N) (Fin b) (MvPolynomial (Fin n) ℂ)}
    (hM : (L.member b).IsFrameMatrix (stack w (show b ≤ N by omega)) M) :
    ∃ l : MvPolynomial (Fin n ⊕ Unit) ℂ, IsLinearIn (Sum.inr ()) l ∧
      (∀ k : Fin n, (k : ℕ) ≠ b → l ∈ supported ℂ {i | i ≠ Sum.inl k}) ∧
      ∃ K : Chain (MvPolynomial (Fin n ⊕ Unit) ℂ ⧸ Ideal.span
          {l * withOne (capEquation w (show b < N by omega) M (X ⟨b + 1, by omega⟩))}) N n,
        IsLocusRing (fun C _ M M' => CrossRel b (A := C) M M') {stackFrame w' hn}
          {stackFrame w hn} K (L.map ((Ideal.Quotient.mkₐ ℂ _).comp withOne).toRingHom) := by
  have hb' : b < n := by omega
  let x : Fin n ⊕ Unit := Sum.inl ⟨b, hb'⟩
  have hxu : (X x : MvPolynomial (Fin n ⊕ Unit) ℂ) ∈ supported ℂ {i | i ≠ Sum.inr ()} :=
    MvPolynomial.X_mem_supported.2 Sum.inl_ne_inr
  have hu (k : Fin n) : (X (Sum.inr ()) : MvPolynomial (Fin n ⊕ Unit) ℂ) ∈
      supported ℂ {i | i ≠ Sum.inl k} :=
    MvPolynomial.X_mem_supported.2 Sum.inr_ne_inl
  have hx (k : Fin n) (hk : (k : ℕ) ≠ b) : (X x : MvPolynomial (Fin n ⊕ Unit) ℂ) ∈
      supported ℂ {i | i ≠ Sum.inl k} :=
    MvPolynomial.X_mem_supported.2 fun e => hk (congrArg Fin.val (Sum.inl_injective e)).symm
  have heval {A : Type} [CommRing A] [Algebra ℂ A] (φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (v : A)
      (p : MvPolynomial (Fin n) ℂ) :
      MvPolynomial.aeval (Sum.elim (fun k => φ (X k)) fun _ => v) (withOne p) = φ p :=
    DFunLike.congr_fun (show (MvPolynomial.aeval
      (Sum.elim (fun k => φ (X k)) fun _ => v)).comp withOne = φ from
        MvPolynomial.algHom_ext fun k => by simp [withOne]) p
  rcases hw with hw | hw
  · subst w'
    refine ⟨X (Sum.inr ()) - X x, ⟨_, hxu, Or.inl rfl⟩, fun k hk => sub_mem (hu k) (hx k hk), ?_⟩
    refine exists_isLocusRing_of_crossGraph hn hb' hL hL X _ fun A _ _ φ ψ => ?_
    rw [crossRel_map_iff_crossGraph w hn hb hL hX hM, map_mul, map_sub, heval]
    simp [x]
  · obtain ⟨L₁, hL₁, hY⟩ := exists_isStackUniversal_coords w' hn
    obtain ⟨P, hP⟩ := exists_crossGraph_swap hw hn hb hL hX hL₁ hY hM
    refine ⟨1 - X (Sum.inr ()) * X x, ⟨_, hxu, Or.inr rfl⟩,
      fun k hk => sub_mem (one_mem _) (mul_mem (hu k) (hx k hk)), ?_⟩
    refine exists_isLocusRing_of_crossGraph hn hb' hL hL₁
      (fun k => if (k : ℕ) = b + 1 then P else X k) _ fun A _ _ φ ψ => ?_
    rw [hP, map_mul, map_sub, map_one, map_mul, heval]
    simp only [MvPolynomial.aeval_X, x, Sum.elim_inl, Sum.elim_inr,
      mul_comm (ψ (X (⟨b, hb'⟩ : Fin n))) (φ (X ⟨b, hb'⟩))]
    refine ⟨fun ⟨h1, h2, h3⟩ => ⟨fun k hk => ?_, h3⟩,
      fun ⟨h1, h3⟩ => ⟨fun k hk hk' => (h1 k hk).trans (by rw [if_neg hk']), ?_, h3⟩⟩
    · rcases eq_or_ne (k : ℕ) (b + 1) with e | e
      · rw [if_pos e, show k = ⟨b + 1, hb⟩ from Fin.ext e, h2]
      · rw [if_neg e, h1 k hk e]
    · exact (h1 ⟨b + 1, hb⟩ (show b + 1 ≠ b by omega)).trans (by rw [if_pos rfl])

/-- In adapted charts the equation of a cap elsewhere is regular on the crossing. -/
theorem exists_isLocusRing_crossChart_regular (hn : n ≤ N) (ha : a + 2 ≤ n) (hb : b + 2 ≤ n)
    (hab : a ≠ b) (hL : IsStackUniversal w hn L)
    (hX : ∀ i : Fin n, IsStepCoord w (i.2.trans_le hn) L (X i))
    (hw : w' = w ∨ IsLetterSwap b w w') :
    ∃ (Q : Type) (_ : CommRing Q) (_ : Algebra ℂ Q) (π : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Q)
      (e : MvPolynomial (Fin n) ℂ) (K : Chain Q N n),
      IsCapDivisor L a e ∧ (∀ q, π e * q = 0 → q = 0) ∧
      IsLocusRing (fun C _ M M' => CrossRel b (A := C) M M') {stackFrame w' hn}
        {stackFrame w hn} K (L.map π.toRingHom) := by
  obtain ⟨Ma, hMa, hea⟩ := exists_isCapDivisor_chart hn ha hL hX (ρ := AlgHom.id ℂ _) L.map_id
  obtain ⟨Mb, hMb⟩ := hL.1.isFramed_member (show b ≤ n by omega)
  obtain ⟨l, hl, hlk, K, hK⟩ := exists_isLocusRing_crossChart hn hb hL hX hw hMb
  refine ⟨_, inferInstance, inferInstance, _, _, K, hea, fun q hq => ?_, hK⟩
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hmem : withOne (capEquation w (show a < N by omega) Ma (X ⟨a + 1, by omega⟩)) * q ∈
      Ideal.span {l * withOne
        (capEquation w (show b < N by omega) Mb (X ⟨b + 1, by omega⟩))} :=
    Ideal.Quotient.eq_zero_iff_mem.1 ((map_mul (Ideal.Quotient.mk _) _ _).trans hq)
  refine Ideal.Quotient.eq_zero_iff_mem.2 (IsSMulRegular.mem_span_comm ?_ (fun x hx => ?_) hmem)
  · exact isSMulRegular_iff_right_eq_zero_of_smul.2 fun x hx =>
      ((isLinearIn_capEquation w hn ha hX hMa).1.rename
        (Sum.inl_injective (α := Fin n) (β := Unit))).eq_zero hx
  · refine mem_span_of_crossEquation_mul_mem hn hX hb hMb ha hMa hab.symm hl ?_ hx
    rcases eq_or_ne (a + 1) b with h | h
    · exact Or.inr (by omega)
    · exact Or.inl (hlk _ h)

/-- **The equation of a cap is regular on the ring of a crossing elsewhere**, as a module over the
ring of either factor. -/
theorem isSMulRegular_crossRel (hn : n ≤ N) (ha : a + 2 ≤ n) (hb : b + 2 ≤ n) (hab : a ≠ b)
    {P B : Type} [CommRing P] [Algebra ℂ P] [CommRing B] [Algebra ℂ B]
    {S T : Finset (Frame N n)} (hS : S.Nonempty) (hT : T.Nonempty) {V : Chain P N n}
    (hV : V.IsUniversalFor T) {e : P} (he : IsCapDivisor V a e) {K : Chain B N n}
    {χ : P →ₐ[ℂ] B}
    (hB : IsLocusRing (fun C _ M M' => CrossRel b (A := C) M M') S T K (V.map χ.toRingHom)) :
    IsSMulRegular B (χ e) := by
  classical
  have hRel : ∀ (A A' : Type) [CommRing A] [CommRing A'] (f : A →+* A') (M : Chain A N n)
      (M' : Chain A N n), CrossRel b M M' → CrossRel b (M.map f) (M'.map f) :=
    fun _ _ _ _ f _ _ h => h.map f
  refine isSMulRegular_iff_right_eq_zero_of_smul.2 fun x hx =>
    Module.eq_zero_of_localization_maximal (fun J _ => Localization.AtPrime J)
      (fun J _ => (IsScalarTower.toAlgHom B B (Localization.AtPrime J)).toLinearMap) x
      fun J _ => ?_
  -- adapted charts at the prime
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let ι : B →ₐ[ℂ] Localization.AtPrime J := IsScalarTower.toAlgHom ℂ B _
  show ι x = 0
  obtain ⟨w, hwL, hwK⟩ :=
    exists_crossChart hn ((hRel _ _ ι.toRingHom _ _ hB.2.2.1).symm) (by omega : b ≤ m)
  obtain ⟨w', hww', hwK'⟩ : ∃ w', (w' = w ∨ IsLetterSwap b w w') ∧
      (K.map ι.toRingHom).IsFramedBy (stackFrame w' hn) :=
    hwK.elim (fun h => ⟨w, Or.inl rfl, h⟩) fun ⟨w', h, h'⟩ => ⟨w', Or.inr h, h'⟩
  let S' : Finset (Frame N (m + 2)) := insert (stackFrame w' hn) S
  let T' : Finset (Frame N (m + 2)) := insert (stackFrame w hn) T
  obtain ⟨R', _, _, U', hU'⟩ := exists_isUniversalFor (S := S') (Finset.insert_nonempty _ _)
  obtain ⟨P', _, _, V', hV'⟩ := exists_isUniversalFor (S := T') (Finset.insert_nonempty _ _)
  obtain ⟨I, K₁, L₁, hB₁, -, -⟩ := exists_isLocusRing_crossRel b (S := S') (T := T')
    (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _) hU' hV'
  obtain ⟨κ, -, hκK, hκL, -⟩ := hB.exists_isLocalizationAway hRel hB₁ hS hT
    (Finset.subset_insert _ _) (Finset.subset_insert _ _)
  obtain ⟨L₀, hL₀, hX⟩ := exists_isStackUniversal_coords w hn
  obtain ⟨Q, _, _, π, e₀, K₀, he₀, hreg, hQ⟩ :=
    exists_isLocusRing_crossChart_regular hn ha hb hab hL₀ hX hww'
  obtain ⟨μ, g, -, hμL, hμ⟩ := hQ.exists_isLocalizationAway hRel hB₁
    (Finset.singleton_nonempty _) (Finset.singleton_nonempty _)
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
  -- the two equations generate the same ideal
  have hspan : Ideal.span {κ (χ e)} = Ideal.span {μ (π e₀)} :=
    span_singleton_eq_of_forall fun A _ _ θ => by
      refine (he A ((θ.comp κ).comp χ)).symm.trans
        (Iff.trans (Iff.of_eq ?_) (he₀ A ((θ.comp μ).comp π)))
      rw [show V.map ((θ.comp κ).comp χ).toRingHom =
          ((V.map χ.toRingHom).map κ.toRingHom).map θ.toRingHom by rw [map_map, map_map]; rfl,
        show L₀.map ((θ.comp μ).comp π).toRingHom =
          ((L₀.map π.toRingHom).map μ.toRingHom).map θ.toRingHom by rw [map_map, map_map]; rfl,
        hκL, hμL]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hspan.ge (Ideal.mem_span_singleton_self _))
  have hκx : κ x = 0 := by
    let := μ.toRingHom.toAlgebra
    have := IsLocalization.mem_map_of_mul_mem (S := _) (Submonoid.powers g) (I := (⊥ : Ideal Q))
      (fun q hq => Ideal.mem_bot.2 (hreg q (Ideal.mem_bot.1 hq))) (q := κ x) (by
        rw [Ideal.map_bot, Ideal.mem_bot, RingHom.algebraMap_toAlgebra]
        exact (congrArg (· * κ x) hc.symm).trans
          (by rw [mul_assoc, ← map_mul κ, show χ e * x = 0 from hx, map_zero, mul_zero]))
    rwa [Ideal.map_bot, Ideal.mem_bot] at this
  obtain ⟨θ, ⟨hθK, hθL⟩, -⟩ := hB₁.2.2.2 _ (K.map ι.toRingHom)
    ((V.map χ.toRingHom).map ι.toRingHom)
    (fun s hs => (Finset.mem_insert.1 hs).elim (fun h => h ▸ hwK') fun h => (hB.1 s h).map _)
    (fun t ht => (Finset.mem_insert.1 ht).elim (fun h => h ▸ hwL) fun h => (hB.2.1 t h).map _)
    (hRel _ _ _ _ _ hB.2.2.1)
  have hθκ : θ.comp κ = ι := hB.algHom_ext (by
      rw [show K.map (θ.comp κ).toRingHom = (K.map κ.toRingHom).map θ.toRingHom from
        (K.map_map _ _).symm, show (V.map χ.toRingHom).map (θ.comp κ).toRingHom =
          ((V.map χ.toRingHom).map κ.toRingHom).map θ.toRingHom from
            (Chain.map_map _ _ _).symm, hκK, hκL, hθK, hθL]
      exact hRel _ _ _ _ _ hB.2.2.1)
    ((K.map_map κ.toRingHom θ.toRingHom).symm.trans (by rw [hκK, hθK]))
    ((Chain.map_map κ.toRingHom θ.toRingHom _).symm.trans (by rw [hκL, hθL]))
  rw [← hθκ]
  exact (congrArg θ hκx).trans (map_zero θ)

end CautisKamnitzer
