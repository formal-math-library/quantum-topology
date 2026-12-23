/-
The caps of a storey negligible in a component of a thin set, with thin discs.
-/
import Canon.Lemmas.DiscEmbedding.Good.RoomCaps
import Canon.Lemmas.DiscEmbedding.Good.ThinComponent
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.FinSurfaces
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Loops
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CapDiscs

/-!
# A thin room about the caps of a storey

Discs on the circles of the corners of the caps are found in all that is off the base and the body.
The next upper part, the caps and the filled corners lie in a thin open set whose part off the
body has one component holding the open caps, met by thin parallels of those discs in collars.
Fingers in this set make the caps negligible in the component, and their double point loops die in
it with the thin discs.

## Main results

* `DiscEmbedding.IsStorey.exists_thinRoom`: the caps, the component and the discs.
-/

open Set Metric Function Module
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}
  {o : Manifold.Orientation (𝓡∂ 4) M} {X S : Set M}
  {P : Set (Σ ι : Type, PlumbedDiscs (𝓡∂ 4) M ι)} {κ : Type} {C : κ → ℂ × ℂ → M} {n : ℕ}

/-- **A thin room about the caps.**  The caps of a storey negligible off the base and the body, with
double point loops dying there, move to caps of a storey with the same body which are negligible in
a component `U` of a thin set about the next upper part and the caps; their double point loops die
in `U` with thin discs which meet it in collars. -/
theorem IsStorey.exists_thinRoom (h : IsStorey (𝓡∂ 4) X C n P S) (hn : 6 ≤ n)
    (hC : ∀ k, IsTube (𝓡∂ 4) circlePeriods (C k)) (hX : IsClosed X)
    (hor : ∀ d ∈ P, d.2.PreservesOrientation ν o)
    (hWc : IsPathConnected (((𝓡∂ 4).interior M \ X) \ storeyBody P S))
    (hnull : ∀ d ∈ P, d.2.HasNullDoubleLoops (((𝓡∂ 4).interior M \ X) \ storeyBody P S))
    (hneg : IsNegligible (((𝓡∂ 4).interior M \ X) \ storeyBody P S) (⋃ d ∈ P, d.2.support))
    {T : ℕ → Set M} (hcut : IsUpperCut (𝓡∂ 4) X P S n fun j => T j ∪ ⋃ d ∈ P, d.2.support)
    (hT : T (n - 2) ⊆ storeyBody P S) :
    ∃ (D' : ∀ d : Σ ι : Type, PlumbedDiscs (𝓡∂ 4) M ι, PlumbedDiscs (𝓡∂ 4) M d.1)
      (U₁ U : Set M) (ι₀ : Type) (_ : Finite ι₀) (D₀ : PlumbedDiscs (𝓡∂ 4) M ι₀) (ε η : ℝ),
      (∃ U₀, IsCapReplacement X P S U₀ X D') ∧
      IsStorey (𝓡∂ 4) X C n ((fun d => ⟨d.1, D' d⟩) '' P)
        (storeyBody P S ∪ ⋃ d ∈ P, (D' d).support) ∧
      storeyBody ((fun d => ⟨d.1, D' d⟩) '' P) (storeyBody P S ∪ ⋃ d ∈ P, (D' d).support) =
        storeyBody P S ∧
      IsOpen U₁ ∧ U₁ ⊆ (𝓡∂ 4).interior M ∧
      U₁ \ storeyBody P S ⊆ ((𝓡∂ 4).interior M \ X) \ storeyBody P S ∧
      T (n - 2) ∪ (⋃ d ∈ P, (D' d).support) ⊆ U₁ ∧
      (∀ γ : C(Circle, ↥(((𝓡∂ 4).interior M \ X) \ storeyBody P S)),
        (∀ z, (γ z : M) ∈ U₁) → γ.Nullhomotopic) ∧
      IsOpen U ∧ IsPathConnected U ∧ U ⊆ U₁ \ storeyBody P S ∧
      IsOpen ((U₁ \ storeyBody P S) \ U) ∧
      (∀ d ∈ P, ∀ i x, ‖x‖ < 1 → (D' d).toFun i (x, 0) ∈ U) ∧
      IsNegligible U (⋃ d ∈ P, (D' d).support) ∧
      IsNegligible (((𝓡∂ 4).interior M \ X) \ storeyBody P S) (⋃ d ∈ P, (D' d).support) ∧
      D₀.support ⊆ ((𝓡∂ 4).interior M \ X) \ storeyBody P S ∧ D₀.PreservesOrientation ν o ∧
      0 < ε ∧ ε < 1 ∧ 0 < η ∧ η ≤ D₀.radius ∧
      (∀ pq ∈ D₀.pairs, ‖pq.1.2‖ + D₀.radius ≤ 1 - ε ∧ ‖pq.2.2‖ + D₀.radius ≤ 1 - ε) ∧
      (∀ i x v, 1 - ε < ‖x‖ → ‖x‖ ≤ 1 → ‖v‖ < η → D₀.toFun i (x, v) ∈ U) ∧
      (∀ i v, ‖v‖ < η →
        {x : ℂ | ‖x‖ < 1 ∧ D₀.toFun i (x, v) ∈ U} = {x | 1 - ε < ‖x‖ ∧ ‖x‖ < 1}) ∧
      ∀ d ∈ P, (D' d).HasNullDoubleLoops
        (U ∪ ⋃ i, D₀.toFun i '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) η)) := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) M
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  obtain ⟨hGc, hPfin, -, -⟩ := h.storeyBody_spec hC
  have := hPfin.to_subtype
  have : ∀ d : P, Finite d.1.1 := fun d => h.finite_cap d.1 d.2
  set G := storeyBody P S with hGdef
  set W := ((𝓡∂ 4).interior M \ X) \ G with hWdef
  have hJX : IsOpen ((𝓡∂ 4).interior M \ X) :=
    ((𝓡∂ 4).isOpen_interior (n := ∞) (by simp)).sdiff hX
  have hW : IsOpen W := hJX.sdiff hGc
  have hWi : W ⊆ (𝓡∂ 4).interior M := sdiff_subset.trans sdiff_subset
  have hWG : Disjoint W G := disjoint_left.2 fun p hp => hp.2
  -- the upper parts
  obtain ⟨hLc₀, hLS₀, hLX₀, -, hnext⟩ := hcut.spec hPfin (j := n - 3) (by omega) (by omega)
  obtain ⟨hLc, hLS, -, hcaps, -⟩ := hcut.spec hPfin (j := n - 2) (by omega) (by omega)
  obtain ⟨hsub, hthin⟩ := hnext (by omega)
  obtain ⟨⟨B, hB, hLB, hBX, hBnull⟩, htori⟩ := hthin _ hJX
    (fun y hy => ⟨h.subset_interior (hLS₀ hy), disjoint_left.1 hLX₀ hy⟩) sdiff_subset
  rw [show n - 3 + 1 = n - 2 by omega] at hLB hsub
  have hrimG : ∀ d ∈ P, ∀ i x, ‖x‖ = 1 → d.2.toFun i (x, 0) ∈ G :=
    fun d hd i x hx => h.rim_mem_storeyBody hC hd hx
  have hopen : ∀ d ∈ P, ∀ i x, ‖x‖ < 1 → d.2.toFun i (x, 0) ∈ W := fun d hd i x hx =>
    ⟨hBX (hLB (hcaps d hd (mem_iUnion.2 ⟨i, x, mem_closedBall_zero_iff.2 hx.le, rfl⟩))),
      fun hG => hG.2 (mem_iUnion₂.2 ⟨d, hd, mem_iUnion.2 ⟨i, x, mem_ball_zero_iff.2 hx, rfl⟩⟩)⟩
  -- discs on the circles of the corners
  obtain ⟨N, g, c, E, A, Q, hc0, hc1, hEto, -, -, -, -, hAE, -, -, hEnull, -, hEball, -, -, -,
      hfins, hdiscs⟩ :=
    h.exists_capDiscs hC hdim hX hor hWc hW hWc subset_rfl hopen hneg hneg hnull
      (htori W hW hWi hWG subset_rfl) hB fun p hp => hLB (Or.inr hp)
  obtain ⟨-, D, -, -, -, -, -, -, -, hDatt, hDor, -, hDrim, -, -⟩ := hdiscs 1 one_pos
  have hfinW : Q.fins ⊆ W := fun p hp => (hfins hp).2.1
  set K := (T (n - 2) ∪ ⋃ d ∈ P, d.2.support) ∪ Q.fins with hKdef
  have hKc : IsCompact K :=
    hLc.union (E.pairs.finite_toSet.isCompact_biUnion fun _ h => Q.isCompact_fin h)
  have hKB : K ⊆ B := union_subset hLB fun p hp => (hfins hp).1
  set Op := ⋃ d ∈ P, ⋃ i, (fun x : ℂ => d.2.toFun i (x, 0)) '' ball 0 1 with hOp
  have hKG : K \ G = Op ∪ Q.fins := by
    ext p
    constructor
    · rintro ⟨(hp | hp) | hp, hpG⟩
      · exact absurd (hT hp) hpG
      · by_contra hno
        exact hpG ⟨hLS (Or.inr hp), fun h => hno (Or.inl h)⟩
      · exact Or.inr hp
    · rintro (hp | hp)
      · obtain ⟨d, hd, hp⟩ := mem_iUnion₂.1 hp
        obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hp
        exact ⟨Or.inl (Or.inr (mem_iUnion₂.2 ⟨d, hd, mem_iUnion.2
          ⟨i, x, ball_subset_closedBall hx, rfl⟩⟩)), (hopen d hd i x (mem_ball_zero_iff.1 hx)).2⟩
      · exact ⟨Or.inr hp, (hfinW hp).2⟩
  have hEop : ∀ k x, ‖x‖ < 1 → E.toFun k (x, 0) ∈
      (fun y : ℂ => (g k.1).1.2.toFun k.2 (y, 0)) '' ball 0 1 := by
    rintro ⟨a, i⟩ x hx
    refine ⟨c • x, mem_ball_zero_iff.2 ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hc0.le]
      exact (mul_le_of_le_one_left (norm_nonneg x) hc1.le).trans_lt hx
    · rw [hEto, Prod.smul_mk, smul_zero]
  have hEK : ∀ k x, ‖x‖ < 1 → E.toFun k (x, 0) ∈ K \ G := fun k x hx => hKG.superset <|
    Or.inl (mem_iUnion₂.2 ⟨(g k.1).1, (g k.1).2, mem_iUnion.2 ⟨k.2, hEop k x hx⟩⟩)
  -- the discs miss `K` and have their rims on it
  have hKW : K \ G ⊆ W := hKG.subset.trans <| union_subset (iUnion₂_subset fun d hd =>
    iUnion_subset fun i => image_subset_iff.2 fun x hx => hopen d hd i x (mem_ball_zero_iff.1 hx))
    hfinW
  have hDK : ∀ k x, ‖x‖ = 1 → D.toFun k (x, 0) ∈ K \ G := fun k x hx => by
    have hxe : Complex.exp ((2 * Real.pi * (x.arg / (2 * Real.pi)) : ℝ) * Complex.I) = x := by
      rw [show 2 * Real.pi * (x.arg / (2 * Real.pi)) = x.arg by field_simp]
      simpa [hx] using Complex.norm_mul_exp_arg_mul_I x
    rw [← hxe, hDrim k]
    refine (Q.loop_line_mem_open k.2 _).elim (fun hm => ?_) fun hm => hKG.superset (Or.inr hm)
    obtain ⟨i, y, hy, hye⟩ := mem_iUnion.1 hm
    exact hye ▸ hEK i y (mem_ball_zero_iff.1 hy)
  have hDball : ∀ k x, ‖x‖ < 1 → D.toFun k (x, 0) ∈ W \ K := fun k x hx => by
    have hno := mt (hDatt k x (mem_closedBall_zero_iff.2 hx.le)).1 hx.ne
    have hxWA : D.toFun k (x, 0) ∈ W \ A := not_not.1 fun h => hno (Or.inl h)
    refine ⟨hxWA.1, ?_⟩
    rintro ((hp | hp) | hp)
    exacts [hxWA.1.2 (hT hp), hno (Or.inr (Or.inl ((hAE.superset hp).resolve_left hxWA.2))),
      hno (Or.inr (Or.inr hp))]
  have hDW : D.support ⊆ W := iUnion_subset fun k => image_subset_iff.2 fun x hx =>
    (mem_closedBall_zero_iff.1 hx).lt_or_eq.elim (fun h => (hDball k x h).1)
      fun h => hKW (hDK k x h)
  -- the pieces: an open cap, or a filled corner with the open cap through its centre
  let piece : (Σ d : P, d.1.1) ⊕ E.pairs → Set M := Sum.elim
    (fun k => (fun x : ℂ => k.1.1.2.toFun k.2 (x, 0)) '' ball 0 1)
    fun z => Q.fin z.1 ∪ (fun y : ℂ => (g z.1.1.1.1).1.2.toFun z.1.1.1.2 (y, 0)) '' ball 0 1
  have hcapc : ∀ (d : Σ ι : Type, PlumbedDiscs (𝓡∂ 4) M ι) i,
      IsPreconnected ((fun x : ℂ => d.2.toFun i (x, 0)) '' ball 0 1) := fun d i =>
    isPreconnected_ball.image _ ((d.2.contMDiffOn i).continuousOn.comp (by fun_prop)
      fun x hx => ⟨ball_subset_ball one_le_two hx, mem_ball_self d.2.radius_pos⟩)
  have hpiece : ∀ k, IsPreconnected (piece k) := by
    rintro (k | z)
    · exact hcapc k.1.1 k.2
    · have hz : ‖z.1.1.2‖ < 1 := by linarith [(E.norm_pairs z.1 z.2).1, E.radius_pos]
      exact (Q.isPreconnected_fin z.2).union _ (Q.centre_mem_fin z.1) (hEop _ _ hz) (hcapc _ _)
  have hpieces : K \ G = ⋃ k, piece k := by
    rw [hKG]
    ext p
    constructor
    · rintro (hp | hp)
      · obtain ⟨d, hd, hp⟩ := mem_iUnion₂.1 hp
        obtain ⟨i, hp⟩ := mem_iUnion.1 hp
        exact mem_iUnion.2 ⟨.inl ⟨⟨d, hd⟩, i⟩, hp⟩
      · obtain ⟨pq, hpq, hp⟩ := mem_iUnion₂.1 hp
        exact mem_iUnion.2 ⟨.inr ⟨pq, hpq⟩, Or.inl hp⟩
    · intro hp
      obtain ⟨k | z, hp⟩ := mem_iUnion.1 hp
      · exact Or.inl (mem_iUnion₂.2 ⟨_, k.1.2, mem_iUnion.2 ⟨k.2, hp⟩⟩)
      · rcases hp with hp | hp
        · exact Or.inr (mem_iUnion₂.2 ⟨z.1, z.2, hp⟩)
        · exact Or.inl (mem_iUnion₂.2 ⟨_, (g _).2, mem_iUnion.2 ⟨_, hp⟩⟩)
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin ((Σ d : P, d.1.1) ⊕ E.pairs)
  have hpieces' : K \ G = ⋃ k, piece (e.symm k) :=
    hpieces.trans (e.symm.surjective.iUnion_comp piece).symm
  -- every piece has a point off the discs, near the rim of its cap
  have hoff : ∀ d ∈ P, ∀ i, ∃ x : ℂ, ‖x‖ < 1 ∧ d.2.toFun i (x, 0) ∉ D.support := by
    intro d hd i
    have hf : ContinuousAt (fun x : ℂ => d.2.toFun i (x, 0)) 1 :=
      ContinuousAt.comp (f := fun x : ℂ => (x, (0 : ℂ)))
        (d.2.continuousAt_toFun i ⟨by simp, mem_ball_self d.2.radius_pos⟩) (by fun_prop)
    have hmem := hf.preimage_mem_nhds (D.isClosed_support.isOpen_compl.mem_nhds
      fun hD => (hDW hD).2 (hrimG d hd i 1 norm_one))
    obtain ⟨x, hx, hxb⟩ := mem_closure_iff_nhds.1
      (show (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) by simp [closure_ball (0 : ℂ) one_ne_zero]) _ hmem
    exact ⟨x, mem_ball_zero_iff.1 hxb, hx⟩
  have hwit : ∀ k, ∃ q ∈ piece k, q ∉ D.support := by
    rintro (k | z)
    · obtain ⟨x, hx, hxD⟩ := hoff _ k.1.2 k.2
      exact ⟨_, ⟨x, mem_ball_zero_iff.2 hx, rfl⟩, hxD⟩
    · obtain ⟨x, hx, hxD⟩ := hoff _ (g z.1.1.1.1).2 z.1.1.1.2
      exact ⟨_, Or.inr ⟨x, mem_ball_zero_iff.2 hx, rfl⟩, hxD⟩
  -- a thin connected set, and in it the component
  obtain ⟨N₁, V, k₀, hN₁, hKN₁, hN₁B, hV, hVW, hNV, hk₀, hKk, hVloops⟩ :=
    exists_isOpen_join_diff hdim hW hWc hWi hWG hGc (h.isSurfaceCovered.mono sdiff_subset) hB
      (fun p hp => (hBX hp).1) (fun p hp => ⟨hBX hp.1, hp.2⟩)
      (hBnull W hW hWi hWG subset_rfl hnull) hKc
      ((h.isSurfaceCovered.mono hLS).union Q.isSurfaceCovered_fins) hKB
      ⟨r, fun k => piece (e.symm k), fun k => hpiece _, hpieces'⟩
  obtain ⟨U₁, U, ε, η, hU₁, hKU₁, hU₁i, hU₁V, hU, hUc, hUU₁, hrest, hKU, hε0, hε1, hη, hηr,
      hpairs, hcollar, htrace, hDη, hstay⟩ :=
    D.exists_thin_component hdim hGc hW hWG hWi hVW hN₁ (hN₁B.trans fun p hp => (hBX hp).1) hNV
      (hV.pathComponentIn k₀) (isPathConnected_pathComponentIn hk₀) pathComponentIn_subset hKc
      hKN₁ hKk hDK hDball
      ⟨r, fun k => piece (e.symm k), fun k => hpiece _, hpieces', fun k _ => hwit _⟩
  set Θ := ⋃ i, D.toFun i '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) η) with hΘdef
  have hΘ : IsOpen Θ := isOpen_iUnion fun i =>
    Manifold.isOpen_image_of_isLocalDiffeomorphAt (isOpen_ball.prod isOpen_ball) fun q hq =>
      D.isLocalDiffeomorphAt_toFun i ⟨ball_subset_ball one_le_two hq.1,
        ball_subset_ball hηr hq.2⟩
  have hU₁W : U₁ \ G ⊆ W := hU₁V.trans hVW
  have hΘW : Θ ⊆ W := iUnion_subset fun i => image_subset_iff.2 fun q hq =>
    hDη i q.1 q.2 (mem_ball_zero_iff.1 hq.1).le (mem_ball_zero_iff.1 hq.2)
  -- the double point loops die in the component with the thin discs
  have hballU : ∀ d ∈ P, ∀ i x, ‖x‖ < 1 → d.2.toFun i (x, 0) ∈ U := fun d hd i x hx =>
    hKU (hKG.superset (Or.inl (mem_iUnion₂.2 ⟨d, hd, mem_iUnion.2
      ⟨i, x, mem_ball_zero_iff.2 hx, rfl⟩⟩)))
  have hnullV : ∀ d ∈ P, d.2.HasNullDoubleLoops ((U₁ \ G) ∪ Θ) := by
    refine (hEnull _).1 fun pq hpq _ x p hp => ?_
    have hsub : U ⊆ (U₁ \ G) ∪ Θ := hUU₁.trans subset_union_left
    refine Q.homotopic_refl_doubleLoop hpq (fun y hy => hsub (hKU (hEK _ y hy)))
      (fun q hq => hsub (hKU (hKG.superset (Or.inr (mem_iUnion₂.2 ⟨pq, hpq, hq⟩)))))
      (fun y q hq => ?_) p hp
    obtain ⟨γ, hγ⟩ := FundamentalGroup.exists_circleMap q
    obtain rfl : γ 1 = y := by simpa using hγ 0
    rw [← show FundamentalGroup.circleLoop γ = q from Path.ext (funext hγ)]
    refine (FundamentalGroup.circleLoop_homotopic_refl_iff γ).2
      (Q.nullhomotopic_of_gatheredRim (pq := pq) D ⟨pq, hpq⟩ (hDrim _) ?_ γ fun s => ?_)
    · rintro _ ⟨z, hz, rfl⟩
      rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt | heq
      · exact Or.inr (mem_iUnion.2 ⟨⟨pq, hpq⟩, (z, 0),
          ⟨mem_ball_zero_iff.2 hlt, mem_ball_self hη⟩, rfl⟩)
      · exact hsub (hKU (hDK _ z heq))
    · have hs : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * Int.fract s) := by
        rw [Circle.exp_eq_exp]
        exact ⟨⌊s⌋, by linear_combination (2 * Real.pi) * (Int.fract_add_floor s).symm⟩
      have ht : Int.fract s ∈ I := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
      rw [hs, show (γ (Circle.exp (2 * Real.pi * Int.fract s))) = q ⟨_, ht⟩ from hγ ⟨_, ht⟩, hq,
        ← Q.loop_add (pq := pq) (((Int.fract s : ℝ) : ℂ), 0) (n := ((⌊s⌋ : ℤ) : ℂ))
          (mem_circlePeriods.2 ⟨⌊s⌋, rfl⟩)]
      congr 2
      show ((Int.fract s : ℝ) : ℂ) + _ = _
      exact_mod_cast Int.fract_add_floor s
  -- the fingers
  obtain ⟨D', hrep, hD', hD'N, hnegU, hnegW', hS', hbody⟩ :=
    h.exists_roomCaps (by omega) hC hdim o hX hcut (N := U₁) (O := U₁ \ G) (V := (U₁ \ G) ∪ Θ)
      (U' := U ∪ Θ) hU₁ (subset_union_left.trans hKU₁) hU₁i (hU₁.sdiff hGc) subset_rfl
      ((hU₁.sdiff hGc).union hΘ) subset_union_left (union_subset hU₁W hΘW) hU hUU₁ hrest
      hstay hballU hnullV
  refine ⟨D', U₁, U, ↥E.pairs, inferInstance, D, ε, η, hrep, hS', hbody, hU₁, hU₁i, hU₁W,
    union_subset (fun p hp => hKU₁ (Or.inl (Or.inl hp))) hD'N, fun γ hγ => ?_, hU, hUc, hUU₁,
    hrest, fun d hd => (hD' d hd).2, hnegU, hnegW', hDW, hDor, hε0, hε1, hη, hηr, hpairs,
    hcollar, htrace, fun d hd => (hD' d hd).1⟩
  exact (FundamentalGroup.circleLoop_homotopic_refl_iff γ).1
    (hVloops _ _ fun t => hU₁V ⟨hγ _, (γ _).2.2⟩)

end DiscEmbedding

end
