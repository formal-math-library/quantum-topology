/-
Terms of operators along paths near two pieces are near those of the pieces.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.ReadingFrame
import Canon.InstantonFloer.Closed.Proofs.Gluing.RestSwitchModel
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedNear

/-!
# Models of operators glued from two pieces

Where operators of paths are, near each time on either side, those of a piece moved in time and
the paths come near the pieces in the order, the readings of their switch squares come near those
of the pieces, as the term is a Lipschitz image of the connection.  So the models of the paths and
of the pieces are spliced.  The pieces are Hessians and interpolating data, seen from any frame.

## Main definitions

* `FarTopology.InstantonClosed.HasTermLift`: terms Lipschitz in the connection.

## Main results

* `FarTopology.InstantonClosed.hasTermLift_homotopy`: interpolating data have such terms.
* `FarTopology.InstantonClosed.hasTermLift_hessian`: so do the Hessians.
* `FarTopology.InstantonClosed.HasTermLift.changeFrame`: seen from another frame.
* `FarTopology.InstantonClosed.isSplicedModel_of_pieces`: the spliced models.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- In the order `n` the linearised operators of `Φ` along paths of connections are moving
equations along `F` whose term at a time is a map of the connection, Lipschitz on balls uniformly
in the time. -/
def HasTermLift (e : OrientedFrame o) (n : ℕ) (F : ℝ → OrientedFrame o)
    (Φ : ℝ → Form M → Pair M → Pair M) : Prop :=
  ∃ Γ : ℝ → Completion (PairFields e) →
      Completion (PairFields e) →L[ℝ] Completion (PairFields e),
    (∀ R : ℝ, ∃ L, 0 ≤ L ∧ ∀ t x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖Γ t x - Γ t y‖ ≤ L * ‖x - y‖) ∧
    ∀ A : ℝ → Form M, (∀ t, IsConnection (A t)) → ∃ K : ℝ → End ℝ (PairFields e),
      IsMovingOperator e F K (pathOperator (fun t => Φ t (A t)) fun _ => 0) ∧
      ∀ t (h : IsConnection (A t)) u,
        Γ t ((trivialScale e).embed n (formField e (A t) h)) ((trivialScale e).embed n u) =
          (trivialScale e).embed n (K t u)

variable [ConnectedSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **Interpolating data have terms Lipschitz in the connection.** -/
theorem hasTermLift_homotopy (H : Homotopy P π P' π') {n : ℕ} (hn : 2 ≤ n) :
    HasTermLift e n H.frame H.operatorAt := by
  obtain ⟨Γ, hΓ, hL⟩ := exists_homotopyTermLift H hn
  refine ⟨Γ, hL, fun A hA => ⟨fun t => homotopyTerm H t (hA t), ?_, fun t h u => hΓ t h u⟩⟩
  convert isMovingOperator_homotopyPathOperator H hA (fun _ => 0) using 1
  funext t
  simp [deformedMovingTerm]

/-- **The Hessians have terms Lipschitz in the connection.** -/
theorem hasTermLift_hessian (P : PerturbationFamily e) (π : P.Element) {n : ℕ} (hn : 2 ≤ n) :
    HasTermLift e n (fun _ => e) fun _ => hessian P π := by
  obtain ⟨H, hf, hc⟩ := exists_constantData P π
  rw [← show H.frame = fun _ => e from funext hf,
    ← show H.operatorAt = fun _ => hessian P π from
      funext fun t => funext fun A => operatorAt_constantData hf hc t A]
  exact hasTermLift_homotopy H hn

omit [ConnectedSpace M] in
/-- A form read in an order of another frame is the image of it by one bounded linear map. -/
theorem exists_formFieldChange (e e' : OrientedFrame o) {n : ℕ} (hn : 2 ≤ n) :
    ∃ T : Completion (PairFields e) →L[ℝ] Completion (PairFields e'),
      ∀ (A : Form M) (hA : IsConnection A),
        T ((trivialScale e).embed n (formField e A hA)) =
          (trivialScale e').embed n (formField e' A hA) := by
  obtain ⟨U, hU, -⟩ := exists_orderCongr e e' n
  have hZ : ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞ fun x =>
      rootDensity e e' x • ContinuousLinearMap.id ℝ imaginaryValues :=
    (contMDiff_rootDensity e e').smul contMDiff_const
  obtain ⟨N, hN⟩ := exists_mulField_lift (e := e) _ hZ hn
  refine ⟨(U.symm : Completion (PairFields e) →L[ℝ] Completion (PairFields e')) ∘L N,
    fun A hA => ?_⟩
  rw [ContinuousLinearMap.comp_apply, hN, ContinuousLinearEquiv.coe_coe, U.symm_apply_eq, hU]
  refine congrArg _ (FrameFields.ext' <| funext fun x => ?_)
  have hv : formField e' A hA x = formField e A hA x := Subtype.ext <| by
    rw [← pairVec_toPair, ← pairVec_toPair, toPair_formField, toPair_formField]
  rw [frameFields_apply, mulField_apply, smul_apply, ContinuousLinearMap.id_apply, hv]

omit [ConnectedSpace M] in
/-- A map of a space to its endomorphisms, Lipschitz on balls, carried to an isomorphic space. -/
theorem exists_carriedLift {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (U : E' ≃L[ℝ] E) (T : E →L[ℝ] E')
    (Γ : ℝ → E' → E' →L[ℝ] E')
    (hΓ : ∀ R : ℝ, ∃ L, 0 ≤ L ∧ ∀ t x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖Γ t x - Γ t y‖ ≤ L * ‖x - y‖) :
    ∃ Γ₁ : ℝ → E → E →L[ℝ] E, (∀ t x v, Γ₁ t x (U v) = U (Γ t (T x) v)) ∧
      ∀ R : ℝ, ∃ L, 0 ≤ L ∧ ∀ t x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
        ‖Γ₁ t x - Γ₁ t y‖ ≤ L * ‖x - y‖ := by
  set Φ := (U.arrowCongr U).toContinuousLinearMap
  refine ⟨fun t x => Φ (Γ t (T x)), fun t x v => by simp [Φ], fun R => ?_⟩
  obtain ⟨L, hL, h⟩ := hΓ (‖T‖ * R)
  refine ⟨‖Φ‖ * (L * ‖T‖), by positivity, fun t x y hx hy => ?_⟩
  rw [← map_sub, mul_assoc, mul_assoc]
  refine (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((h t _ _
    ((T.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
    ((T.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))).trans
      (mul_le_mul_of_nonneg_left ?_ hL)) (norm_nonneg _))
  rw [← map_sub]
  exact T.le_opNorm _

omit [ConnectedSpace M] in
/-- **Terms Lipschitz in the connection seen from another frame.** -/
theorem HasTermLift.changeFrame {n : ℕ} (hn : 2 ≤ n) {F : ℝ → OrientedFrame o}
    {Φ : ℝ → Form M → Pair M → Pair M} (h : HasTermLift e' n F Φ) : HasTermLift e n F Φ := by
  obtain ⟨Γ, hΓL, hΓ⟩ := h
  obtain ⟨U, hU, -⟩ := exists_orderCongr e e' n
  obtain ⟨T, hT⟩ := exists_formFieldChange e e' hn
  obtain ⟨Γ₁, hΓ₁, hΓ₁L⟩ := exists_carriedLift U T Γ hΓL
  refine ⟨Γ₁, hΓ₁L, fun A hA => ?_⟩
  obtain ⟨K, hK, hKΓ⟩ := hΓ A hA
  refine ⟨_, hK.changeFrame, fun t hc u => ?_⟩
  obtain ⟨v, rfl⟩ := (frameFields e e').surjective u
  rw [← hU, hΓ₁, hT, hKΓ t hc, hU]
  simp [LinearEquiv.conj_apply_apply, ← LinearIsometryEquiv.toLinearEquiv_symm]

omit [ConnectedSpace M] in
/-- A path with ends is bounded in an order. -/
theorem exists_norm_embed_le_of_isEndPath {α β : Form M} {A : ℝ → Form M}
    (hA : IsEndPath e α β A) (hα : IsConnection α) (hβ : IsConnection β) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t (h : IsConnection (A t)),
      ‖(trivialScale e).embed n (formField e (A t) h)‖ ≤ C := by
  obtain ⟨C, -, -, -, -, hC⟩ := exists_bound_connectionEmbed isConnection_trivial hA hα hβ n
  simp only [connectionEmbed_trivial] at hC
  exact ⟨C, (norm_nonneg _).trans (hC 0), fun t _ => hC t⟩

omit [ConnectedSpace M] in
/-- Near connections the readings of the switch models of operators equal to a piece moved in
time are near those of the piece. -/
theorem exists_norm_switchModel_sub_le {n : ℕ} (hn : 2 ≤ n) {d : ℝ}
    {Ψ : ℝ → Form M → Pair M → Pair M} {G : ℝ → OrientedFrame o} (hΨ : HasTermLift e n G Ψ)
    {α β : Form M} {A : ℝ → Form M} (hA : IsEndPath e α β A) (hα : IsConnection α)
    (hβ : IsConnection β) {D₀ D₁ : PairPath M → PairPath M} {r₀ : ℝ}
    {BA : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {W₀ W₁ : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hmA : IsSwitchModel e n d (fun t => Ψ t (A t)) D₀ D₁ G r₀ BA W₀ W₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ {Φ : ℝ → Form M → Pair M → Pair M} {q : ℝ → Form M}
      {E₀ E₁ : PairPath M → PairPath M} {F : ℝ → OrientedFrame o} {r : ℝ}
      {B : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
      {Z₀ Z₁ : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
      (t c : ℝ), (∀ s, IsConnection (q s)) →
      IsSwitchModel e n d (fun s => Φ s (q s)) E₀ E₁ F r B Z₀ Z₁ →
      F =ᶠ[𝓝 t] (fun s => G (s - c)) →
      (∀ A', IsConnection A' → ∀ v, IsSmoothPair v → Φ t A' v = Ψ (t - c) A' v) →
      (∀ (hp' : IsConnection (q t)) (hA' : IsConnection (A (t - c))),
        ‖(trivialScale e).embed n (formField e (q t) hp') -
          (trivialScale e).embed n (formField e (A (t - c)) hA')‖ ≤ η) →
      ∀ j, ‖B j t - BA j (t - c)‖ ≤ ε := by
  obtain ⟨C, hC, hlip⟩ := exists_norm_deformed_lift_sub_le (e := e) hn
  obtain ⟨Γ, hΓL, hΓ⟩ := hΨ
  obtain ⟨R, hR, hAR⟩ := exists_norm_embed_le_of_isEndPath hA hα hβ n
  obtain ⟨L, hL, hLb⟩ := hΓL (R + 1)
  refine ⟨min 1 (ε / (C * L + 1)), lt_min one_pos (div_pos hε (by positivity)),
    fun {Φ q E₀ E₁ F r B Z₀ Z₁} t c hc hmx hF hΦ hd j => ?_⟩
  obtain ⟨K₁, hK₁, hK₁Γ⟩ := hΓ A hA.1
  obtain ⟨J, hJ, hJΓ⟩ := hΓ (fun s => q (s + c)) fun s => hc _
  obtain ⟨-, K, -, -, -, hK, -, -⟩ := id hmx.linearised
  have hKJ : K t = J (t - c) := by
    refine hK.term_eq hJ ?_ fun v hv => ?_
    · have ht : Tendsto (fun s => t + s) (𝓝 (0 : ℝ)) (𝓝 t) :=
        (continuous_const.add continuous_id).tendsto' _ _ (by simp)
      exact (ht.eventually hF).mono fun s hs => hs.trans (congrArg G (by ring))
    · rw [sub_add_cancel]
      exact hΦ _ (hc t) v hv
  have hval : ∀ {L' : ℝ → Pair M → Pair M} {G' : ℝ → OrientedFrame o}
      {K' : ℝ → End ℝ (PairFields e)} {D₀' D₁' : PairPath M → PairPath M} {r' : ℝ}
      {B' : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
      {W₀' W₁' : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)},
      IsMovingOperator e G' K' (pathOperator L' fun _ => 0) →
      IsSwitchModel e n d L' D₀' D₁' G' r' B' W₀' W₁' → ∀ s u,
      B' j s ((trivialScale e).embed n u) = (trivialScale e).embed n
          ((K' s + ((j : ℕ) : ℝ) • deformIncrement e (G' s) (K' s)) u) -
        d • (trivialScale e).embed n u := fun {L' G' K' D₀' D₁' r' B' W₀' W₁'} hK' hm' s u => by
    fin_cases j
    · simpa [deformedMovingTerm] using IsReadOperator.apply_embed hK' hm'.linearised s u
    · simpa [deformedMovingTerm] using IsReadOperator.apply_embed hK' hm'.complexLinear s u
  have hx := hd (hc t) (hA.1 _)
  set xp := (trivialScale e).embed n (formField e (q t) (hc t))
  set xA := (trivialScale e).embed n (formField e (A (t - c)) (hA.1 _))
  have hxA : ‖xA‖ ≤ R := hAR _ _
  have hxp : ‖xp‖ ≤ R + 1 :=
    (norm_le_norm_add_norm_sub' _ _).trans (add_le_add hxA (hx.trans (min_le_left _ _)))
  refine (hlip (G (t - c)) (σ := ((j : ℕ) : ℝ)) ⟨Nat.cast_nonneg _,
    by exact_mod_cast Nat.lt_succ_iff.1 j.2⟩ (X := B j t) (X' := BA j (t - c))
    (K := K t) (K' := K₁ (t - c)) (X₀ := Γ (t - c) xp) (X₀' := Γ (t - c) xA)
    (fun u => by rw [← show F t = G (t - c) from hF.self_of_nhds]; exact hval hK hmx t u)
    (hval hK₁ hmA (t - c))
    (fun u => ?_) fun u => hK₁Γ _ _ u).trans ?_
  · have hxe : (trivialScale e).embed n (formField e (q (t - c + c)) (hc _)) = xp := by
      simp only [xp, sub_add_cancel]
    rw [hKJ, ← hJΓ (t - c) (hc _) u, hxe]
  · refine (mul_le_mul_of_nonneg_left ((hLb _ _ _ hxp (hxA.trans (le_add_of_nonneg_right
      zero_le_one))).trans (mul_le_mul_of_nonneg_left (hx.trans (min_le_right _ _)) hL))
        hC).trans ?_
    rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hC hL]

omit [ConnectedSpace M] in
/-- **Models along paths near two pieces are spliced** with those of the pieces, where near each
time on either side the operators are those of the piece moved in time. -/
theorem isSplicedModel_of_pieces {X : Type*} {l : Filter X} {a b : X → ℝ} {n : ℕ} (hn : 2 ≤ n)
    {d : ℝ} {α β β₂ γ : Form M} {A₁ A₂ : ℝ → Form M} {p : X → ℝ → Form M}
    (hA₁ : IsEndPath e α β A₁) (hA₂ : IsEndPath e β₂ γ A₂) (hα : IsConnection α)
    (hβ : IsConnection β) (hβ₂ : IsConnection β₂) (hγ : IsConnection γ)
    (hp : IsNearPieces e l a b A₁ A₂ p) (hpc : ∀ᶠ x in l, ∀ t, IsConnection (p x t))
    {F₁ F₂ : ℝ → OrientedFrame o} {F : X → ℝ → OrientedFrame o}
    {Φ₁ Φ₂ : ℝ → Form M → Pair M → Pair M} {Φ : X → ℝ → Form M → Pair M → Pair M}
    (h₁ : HasTermLift e n F₁ Φ₁) (h₂ : HasTermLift e n F₂ Φ₂)
    (hgap : Tendsto (fun x => b x - a x) l atTop)
    (hleft : ∀ ρ, ∀ᶠ x in l, ∀ t, t ≤ (a x + b x) / 2 + ρ →
      F x =ᶠ[𝓝 t] (fun r => F₁ (r - a x)) ∧
        ∀ A, IsConnection A → ∀ v, IsSmoothPair v → Φ x t A v = Φ₁ (t - a x) A v)
    (hright : ∀ ρ, ∀ᶠ x in l, ∀ t, (a x + b x) / 2 - ρ ≤ t →
      F x =ᶠ[𝓝 t] (fun r => F₂ (r - b x)) ∧
        ∀ A, IsConnection A → ∀ v, IsSmoothPair v → Φ x t A v = Φ₂ (t - b x) A v)
    {Dm Dp Dn Dq : PairPath M → PairPath M} {Em Eq : X → PairPath M → PairPath M} {r₁ r₂ : ℝ}
    {r : X → ℝ}
    {B₁ B₂ : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {B : X → Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {Xm Xp Yn Yq : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    {Zm Zq : X → Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hm₁ : IsSwitchModel e n d (fun t => Φ₁ t (A₁ t)) Dm Dp F₁ r₁ B₁ Xm Xp)
    (hm₂ : IsSwitchModel e n d (fun t => Φ₂ t (A₂ t)) Dn Dq F₂ r₂ B₂ Yn Yq)
    (hm : ∀ᶠ x in l, IsSwitchModel e n d (fun t => Φ x t (p x t)) (Em x) (Eq x) (F x) (r x) (B x)
      (Zm x) (Zq x)) :
    IsSplicedModel e l a b F₁ F₂ F B₁ B₂ B := by
  refine ⟨hgap, fun ρ => ?_, fun ρ => ?_, fun ρ ε hε => ?_, fun ρ ε hε => ?_⟩
  · exact (hleft ρ).mono fun x hx t ht => (hx t ht).1.self_of_nhds
  · exact (hright ρ).mono fun x hx t ht => (hx t ht).1.self_of_nhds
  · obtain ⟨η, hη, h⟩ := exists_norm_switchModel_sub_le hn h₁ hA₁ hα hβ hm₁ hε
    filter_upwards [hleft ρ, hp n ρ η hη, hpc, hm] with x hl hn' hc hmx t ht j
    exact h t (a x) hc hmx (hl t ht).1 (hl t ht).2 (hn'.1 t ht) j
  · obtain ⟨η, hη, h⟩ := exists_norm_switchModel_sub_le hn h₂ hA₂ hβ₂ hγ hm₂ hε
    filter_upwards [hright ρ, hp n ρ η hη, hpc, hm] with x hl hn' hc hmx t ht j
    exact h t (b x) hc hmx (hl t ht).1 (hl t ht).2 (hn'.2 t ht) j

end FarTopology.InstantonClosed

end
