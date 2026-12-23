/-
The infinite cyclic covering of a cyclic cover off the branch set.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.DeformationFiniteness
import Canon.Lemmas.CassonGordon.SliceCover.DoubleCoverExists
import Canon.Lemmas.CassonGordon.SliceCover.RadialVanishing
import Canon.Lemmas.Covering.PullbackConnected
import Canon.Lemmas.Covering.PullbackPieces
import Mathlib.Analysis.Convex.Contractible

/-!
# The infinite cyclic covering off the branch set

The infinite cyclic covering of the complement of a flat plane lifts to the double covering and
is there an infinite cyclic covering for the even translations.  Pulled back to a cyclic
covering of prime power degree of the completion, off the branch set, it is a covering of the
same degree of the infinite cyclic covering: it is path-connected and, when the plane is a cone
outside a ball, has finite dimensional rational cohomology of positive degree.

## Main results

* `CassonGordon.exists_infiniteCyclicLift`.
* `CassonGordon.exists_branchFreeCover`.
-/

open Set Metric TopManifold Topology SingularHomology CategoryTheory AlgebraicTopology unitInterval
  MulOpposite

noncomputable section

namespace CassonGordon

/-- An infinite cyclic quotient covering is surjected onto by loops, so a loop that it does not
move is killed in an infinite cyclic first homology. -/
theorem monoidHom_eq_one_of_monodromy_eq {X E₀ : Type} [TopologicalSpace X] [PathConnectedSpace X]
    [TopologicalSpace E₀] [PathConnectedSpace E₀] [AddAction ℤ E₀] {q₀ : E₀ → X}
    (hq₀ : IsAddQuotientCoveringMap q₀ ℤ) {x : X} (e : q₀ ⁻¹' {x})
    (l : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X) ≃+ ℤ) {γ : FundamentalGroup X x}
    (hγ : hq₀.isCoveringMap.monodromy γ e = e) {A : Type*} [CommGroup A]
    (χ : FundamentalGroup X x →* A) : χ γ = 1 := by
  obtain ⟨g, hg⟩ := intLoopClass_surjective x (l.symm 1)
  set n := l (intLoopClass x (Additive.ofMul γ)) with hn
  have key : ∀ {B : Type} [CommGroup B] (φ : FundamentalGroup X x →* B) (δ : FundamentalGroup X x),
      φ δ = φ g.toMul ^ l (intLoopClass x (Additive.ofMul δ)) := by
    intro B _ φ δ
    rw [← map_zpow]
    refine monoidHom_apply_eq_of_loopClass_eq φ (l.injective ?_)
    rw [ofMul_zpow, map_zsmul, map_zsmul, ofMul_toMul, hg, l.apply_symm_apply, smul_eq_mul,
      mul_one]
  let β := hq₀.fundamentalGroupToMulOpposite e
  have h1 : β γ = 1 := by
    rw [hq₀.fundamentalGroupToMulOpposite_apply_eq_Iff, unop_one, one_smul, hγ]
  obtain ⟨δ, hδ⟩ := hq₀.fundamentalGroupToMulOpposite_surjective e (op (Multiplicative.ofAdd 1))
  have h2 : (β g.toMul).unop.toAdd * n = 0 := by
    have h := congrArg (fun b => b.unop.toAdd) ((key β γ).symm.trans h1)
    simp only [unop_zpow, toAdd_zpow, unop_one, toAdd_one, smul_eq_mul] at h
    rw [mul_comm]
    exact h
  have h3 : (β g.toMul).unop.toAdd ≠ 0 := fun h0 => by
    have h := congrArg (fun b => b.unop.toAdd) ((key β δ).symm.trans hδ)
    simp only [MulOpposite.unop_zpow, toAdd_zpow, MulOpposite.unop_op, h0, smul_zero,
      toAdd_ofAdd] at h
    exact zero_ne_one h
  obtain hn0 := (mul_eq_zero.1 h2).resolve_left h3
  have hm0 : intLoopClass x (Additive.ofMul γ) = intLoopClass x (Additive.ofMul 1) :=
    l.injective (by rw [← hn, hn0, ofMul_one, map_zero, map_zero])
  rw [monoidHom_apply_eq_of_loopClass_eq χ hm0, map_one]

/-- The even translations. -/
abbrev evenTranslation (E₀ : Type) [AddAction ℤ E₀] : AddAction ℤ E₀ where
  vadd k x := (2 * k) +ᵥ x
  zero_vadd x := by
    show (2 * 0 : ℤ) +ᵥ x = x
    rw [mul_zero, zero_vadd]
  add_vadd k l x := by
    show (2 * (k + l)) +ᵥ x = (2 * k) +ᵥ ((2 * l) +ᵥ x)
    rw [mul_add, add_vadd]

section Lift

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] {f : ℝ × ℝ → X}
  (hf : IsClosedEmbedding f) (hflat : ∀ q, HasFlatChartAt 4 2 (range f) (f q))
  (hX : IsAcyclic (ModuleCat.of ℤ ℤ) (univ : Set X))
  {Edbl : Type} [TopologicalSpace Edbl] [PathConnectedSpace Edbl] {p : Edbl → ↥(range f)ᶜ}
  (hp : IsCoveringMap p) (h2 : ∀ x, Nat.card (p ⁻¹' {x}) = 2)
  {T : Edbl ≃ₜ Edbl} (hT : ∀ a, T (T a) = a) (hfree : ∀ a, T a ≠ a) (hpT : ∀ a, p (T a) = p a)
  (hfib : ∀ a b, p a = p b → b = a ∨ b = T a)

include hf hflat hX hp h2 hT hfree hpT hfib in
/-- **The lift of the infinite cyclic covering to the double covering.** -/
theorem exists_infiniteCyclicLift :
    ∃ (E₀ : Type) (_ : TopologicalSpace E₀) (_ : AddAction ℤ E₀) (q₀ : E₀ → ↥(range f)ᶜ)
      (lam : C(E₀, Edbl)), IsAddQuotientCoveringMap q₀ ℤ ∧ PathConnectedSpace E₀ ∧
        (∀ x, p (lam x) = q₀ x) ∧
        @IsAddQuotientCoveringMap E₀ Edbl _ _ lam ℤ _ (evenTranslation E₀) := by
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) X
  have hU : IsOpen (range f)ᶜ := hf.isClosed_range.isOpen_compl
  have : LocallyPathConnectedSpace ↥(range f)ᶜ := hU.locallyPathConnectedSpace
  have : PathConnectedSpace ↥(range f)ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_range_plane hf hflat hX)
  obtain ⟨l⟩ := nonempty_homology_one_compl_range_plane_addEquiv hf hflat hX
  obtain ⟨E₀, _, _, q₀, hq₀, hE₀⟩ := exists_isAddQuotientCoveringMap_int_of_homology
    (IsOpen.semilocallySimplyConnected_of_forall_exists_chart (EuclideanSpace ℝ (Fin 4))
      (fun x => ⟨chartAt _ x, mem_chart_source _ x⟩) hU) l
  have := hq₀.toContinuousConstVAdd
  have : LocallyPathConnectedSpace E₀ :=
    hq₀.isCoveringMap.isLocalHomeomorph.locallyPathConnectedSpace
  obtain ⟨a₀⟩ := (inferInstance : Nonempty E₀)
  let q₀c : C(E₀, ↥(range f)ᶜ) := ⟨q₀, hq₀.continuous⟩
  obtain ⟨e₀, he₀⟩ : ∃ e₀, p e₀ = q₀ a₀ := by
    obtain ⟨⟨b, hb⟩⟩ := (Nat.card_pos_iff.1 (by rw [h2 (q₀ a₀)]; norm_num)).1
    exact ⟨b, hb⟩
  obtain ⟨χ, -, hχ⟩ := hp.exists_monoidHom_zmod_two (h2 _) ⟨e₀, he₀⟩
  obtain ⟨lam, ⟨-, hlam⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts_of_range_le (f := q₀c) (a₀ := a₀) he₀ (by
      rintro γ ⟨Γ, rfl⟩
      refine (hp.mem_range_mapOfEq_iff ⟨e₀, he₀⟩ _).2 ((hχ _).2 ?_)
      refine monoidHom_eq_one_of_monodromy_eq hq₀ ⟨a₀, rfl⟩ l ?_ χ
      exact hq₀.isCoveringMap.monodromy_eq_of_map_eq (ex := ⟨a₀, rfl⟩) (ey := ⟨a₀, rfl⟩) Γ
        (Path.Homotopic.Quotient.cast_rfl_rfl _).symm)
  have hpl : ∀ x, p (lam x) = q₀ x := congrFun hlam
  have hshift : ∀ n : ℤ, ∀ x, q₀ (n +ᵥ x) = q₀ x := fun n x =>
    hq₀.apply_eq_iff_mem_orbit.2 ⟨n, rfl⟩
  have hsurj : Function.Surjective lam := fun b => by
    let δ := PathConnectedSpace.somePath (lam a₀) b
    let γ : C(I, ↥(range f)ᶜ) := ⟨p ∘ δ, hp.continuous.comp δ.continuous⟩
    have h0 : γ 0 = q₀ a₀ := (congrArg p δ.source).trans (hpl a₀)
    let Δ := hq₀.isCoveringMap.liftPath γ a₀ h0
    refine ⟨Δ 1, Eq.trans (congrFun (hp.eq_of_comp_eq (lam.continuous.comp Δ.continuous)
      δ.continuous ?_ (0 : I) ?_) 1) δ.target⟩
    · exact funext fun t => (hpl _).trans
        (congrFun (hq₀.isCoveringMap.liftPath_lifts γ a₀ h0) t)
    · exact (congrArg lam (hq₀.isCoveringMap.liftPath_zero γ a₀ h0)).trans δ.source.symm
  have hcases : ∀ g : C(E₀, Edbl), (∀ x, p (g x) = q₀ x) →
      g a₀ = lam a₀ → ∀ x, g x = lam x := fun g hg h x =>
    congrFun (hp.eq_of_comp_eq g.continuous lam.continuous
      (funext fun x => (hg x).trans (hpl x).symm) a₀ h) x
  -- the translation by one exchanges the sheets
  have hone : ∀ x, lam ((1 : ℤ) +ᵥ x) = T (lam x) := by
    rcases hfib _ _ ((hpl _).trans ((hshift 1 a₀).symm.trans (hpl _).symm)) with h | h
    · have hinv := hcases
        ⟨fun x => lam ((1 : ℤ) +ᵥ x), lam.continuous.comp (continuous_const_vadd 1)⟩
        (fun x => (hpl _).trans (hshift 1 x)) h
      have hall : ∀ n : ℤ, ∀ x, lam (n +ᵥ x) = lam x := fun n => by
        induction n using Int.induction_on with
        | zero => intro x; rw [zero_vadd]
        | succ i ih => intro x; rw [add_vadd, ih]; exact hinv x
        | pred i ih =>
          intro x
          rw [sub_eq_add_neg, add_vadd, ih]
          refine (hinv _).symm.trans (congrArg lam ?_)
          show (1 : ℤ) +ᵥ ((-1 : ℤ) +ᵥ x) = x
          rw [vadd_vadd, add_neg_cancel, zero_vadd]
      obtain ⟨x', hx'⟩ := hsurj (T (lam a₀))
      obtain ⟨n, rfl⟩ := hq₀.apply_eq_iff_mem_orbit.1
        (show q₀ x' = q₀ a₀ by rw [← hpl, hx', hpT, hpl])
      exact absurd (hx'.symm.trans (hall n a₀)) (hfree _)
    · intro x
      have h' := hcases ⟨fun x => T (lam ((1 : ℤ) +ᵥ x)),
        T.continuous.comp (lam.continuous.comp (continuous_const_vadd 1))⟩
        (fun x => (hpT _).trans ((hpl _).trans (hshift 1 x)))
        ((congrArg T h).trans (hT _)) x
      exact (hT _).symm.trans (congrArg T h')
  have hn : ∀ n : ℤ, ∀ x, lam (n +ᵥ x) = if Even n then lam x else T (lam x) := fun n => by
    induction n using Int.induction_on with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      rw [add_vadd, ih]
      simp only [Int.even_add_one, hone]
      by_cases h : Even (i : ℤ) <;> simp [h, hT]
    | pred i ih =>
      intro x
      have hm : lam ((-1 : ℤ) +ᵥ x) = T (lam x) := by
        rw [← hT (lam ((-1 : ℤ) +ᵥ x)), ← hone, vadd_vadd, add_neg_cancel, zero_vadd]
      rw [sub_eq_add_neg, add_vadd, ih, hm]
      by_cases h : Even (i : ℤ) <;> simp [h, hT, Int.even_add]
  refine ⟨E₀, inferInstance, inferInstance, q₀, lam, hq₀, hE₀, hpl, ?_⟩
  have hloc : IsLocalHomeomorph lam := IsLocalHomeomorph.of_comp (g := p)
    (by rw [show p ∘ lam = q₀ from funext hpl]; exact hq₀.isCoveringMap.isLocalHomeomorph)
    hp.isLocalHomeomorph lam.continuous
  refine @IsAddQuotientCoveringMap.mk E₀ Edbl _ _ lam ℤ _ (evenTranslation E₀)
    (hloc.isOpenMap.isQuotientMap lam.continuous hsurj)
    (@ContinuousConstVAdd.mk ℤ E₀ _ (evenTranslation E₀).toVAdd
      fun k => continuous_const_vadd (2 * k)) (fun {x y} => ⟨fun e => ?_, ?_⟩) fun x => ?_
  · obtain ⟨n, rfl⟩ := hq₀.apply_eq_iff_mem_orbit.1 (by rw [← hpl, e, hpl] : q₀ x = q₀ y)
    have he : lam (n +ᵥ y) = lam y := e
    rw [hn] at he
    by_cases h : Even n
    · obtain ⟨k, rfl⟩ := h
      exact ⟨k, show (2 * k) +ᵥ y = (k + k) +ᵥ y by rw [two_mul]⟩
    · rw [if_neg h] at he
      exact absurd he (hfree _)
  · rintro ⟨k, rfl⟩
    show lam ((2 * k) +ᵥ y) = lam y
    rw [hn, if_pos (even_two_mul k)]
  · obtain ⟨U, hU, hdis⟩ := hq₀.disjoint x
    exact ⟨U, hU, fun k hk => (mul_eq_zero.1 (hdis (2 * k) hk)).resolve_left two_ne_zero⟩

end Lift

section BranchFree

variable {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)}
  (hf : IsClosedEmbedding f) (hflat : ∀ q, HasFlatChartAt 4 2 (range f) (f q))
  (hcone : ∀ x (c : ℝ), 1 ≤ ‖x‖ → 0 < c → 1 ≤ ‖c • x‖ → (c • x ∈ range f ↔ x ∈ range f))
  {Edbl : Type} [TopologicalSpace Edbl] [PathConnectedSpace Edbl] {p : Edbl → ↥(range f)ᶜ}
  (hp : IsCoveringMap p) (h2 : ∀ x, Nat.card (p ⁻¹' {x}) = 2)
  {T : Edbl ≃ₜ Edbl} (hT : ∀ a, T (T a) = a) (hfree : ∀ a, T a ≠ a) (hpT : ∀ a, p (T a) = p a)
  (hfib : ∀ a b, p a = p b → b = a ∨ b = T a)
  {G : Type} [CommGroup G] [Fintype G] {P a : ℕ} [Fact P.Prime] {g : G}
  (hg : orderOf g = P ^ a) (hgen : ∀ x : G, x ∈ Subgroup.zpowers g)
  {Uh : Type} [TopologicalSpace Uh] [T2Space Uh] [MulAction G Uh]
  {q : C(Uh, Completion p)} (hq : IsQuotientCoveringMap q G)
  (hU₀ : IsPathConnected (q ⁻¹' range Completion.ofCover))
  (ρ : ↥(q ⁻¹' range Completion.ofCover) ≃ₜ ↥(q ⁻¹' range Completion.ofCover))
  (hρ : ∀ y, (ρ y : Uh) = g • (y : Uh))

include hf hflat hcone hp h2 hT hfree hpT hfib hg hgen hq hU₀ hρ in
/-- **The covering off the branch set.**  It is path-connected, `g` lifts to it and it has finite
dimensional rational cohomology of positive degree. -/
theorem exists_branchFreeCover :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : T2Space E) (_ : AddAction ℤ E)
      (πU : E → ↥(q ⁻¹' range Completion.ofCover)) (Gh : E ≃ₜ E),
      IsAddQuotientCoveringMap πU ℤ ∧ PathConnectedSpace E ∧ (∀ e, πU (Gh e) = ρ (πU e)) ∧
        (∀ e, Gh ((1 : ℤ) +ᵥ e) = (1 : ℤ) +ᵥ Gh e) ∧
        (∀ e, (Gh : E → E)^[P ^ a] e = e) ∧
        ∀ k, FiniteDimensional ℚ (singularCohomologyB ℚ E ℚ (k + 1)) := by
  have hX := isAcyclic_univ_of_contractibleSpace (X := EuclideanSpace ℝ (Fin 4))
  obtain ⟨E₀, _, aE₀, q₀, lam, hq₀, _, hpl, hlam⟩ :=
    exists_infiniteCyclicLift hf hflat hX hp h2 hT hfree hpT hfib
  have : T2Space E₀ := hq₀.isCoveringMap.t2Space
  have : T2Space Edbl := hp.t2Space
  have hsmul : ∀ (h : G) u, q (h • u) = q u := fun h u => hq.map_smul h
  have hcs := hq.isCancelSMul
  have := hq.toContinuousConstSMul
  have hι := Completion.isOpenEmbedding_ofCover (p := p) hp.continuous
  let hE : Edbl ≃ₜ ↥(range (Completion.ofCover (p := p))) := hι.isEmbedding.toHomeomorph
  let ι : C(↥(q ⁻¹' range Completion.ofCover), Edbl) :=
    (hE.symm : C(↥(range (Completion.ofCover (p := p))), Edbl)).comp
      ⟨(range Completion.ofCover).restrictPreimage q,
        (q.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hιq : ∀ u, Completion.ofCover (ι u) = q u.1 := fun u =>
    congrArg Subtype.val (hE.apply_symm_apply _)
  have hιcov : IsCoveringMap ι := (hq.isCoveringMap.restrictPreimage _).homeomorph_comp hE.symm
  have hιsurj : Function.Surjective ι := fun b => by
    obtain ⟨u, hu⟩ := hq.surjective (Completion.ofCover b)
    exact ⟨⟨u, b, hu.symm⟩, Completion.ofCover_injective ((hιq _).trans hu)⟩
  let _ : MulAction G ↥(q ⁻¹' range Completion.ofCover) :=
    { smul := fun h u => ⟨h • u.1, by rw [mem_preimage, hsmul]; exact u.2⟩
      one_smul := fun u => Subtype.ext (one_smul G u.1)
      mul_smul := fun h h' u => Subtype.ext (mul_smul h h' u.1) }
  have : ContinuousConstSMul G ↥(q ⁻¹' range Completion.ofCover) :=
    ⟨fun h => ((continuous_const_smul h).comp continuous_subtype_val).subtype_mk _⟩
  have : IsCancelSMul G ↥(q ⁻¹' range Completion.ofCover) :=
    ⟨fun h h' u e => IsCancelSMul.right_cancel h h' u.1 (congrArg Subtype.val e)⟩
  have hιfib : ∀ u v, ι u = ι v ↔ u ∈ MulAction.orbit G v := fun u v => by
    refine ⟨fun e => ?_, fun ⟨h, hh⟩ => Completion.ofCover_injective (p := p) ?_⟩
    · obtain ⟨h, hh⟩ := hq.apply_eq_iff_mem_orbit.1
        ((hιq u).symm.trans ((congrArg _ e).trans (hιq v)))
      exact ⟨h, Subtype.ext hh⟩
    · rw [hιq, hιq, ← hh]
      exact hsmul h v.1
  have hιquot : IsQuotientCoveringMap ι G := (isQuotientCoveringMap_iff_isCoveringMap_and _ G).2
    ⟨hιcov, hιsurj, inferInstance, inferInstance, fun {u v} => hιfib u v⟩
  -- the pull-back of the lift along the covering
  let E := {z : ↥(q ⁻¹' range Completion.ofCover) × E₀ // ι z.1 = lam z.2}
  let aE : AddAction ℤ E :=
    @IsAddQuotientCoveringMap.pullbackAddAction _ _ _ _ _ ℤ _ (evenTranslation E₀) _ hlam ι
  let πU : E → ↥(q ⁻¹' range Completion.ofCover) := fun z => z.1.1
  have hπU : IsAddQuotientCoveringMap πU ℤ :=
    @IsAddQuotientCoveringMap.pullback _ _ _ _ _ _ ℤ _ (evenTranslation E₀) _ hlam ι ι.continuous
  have hιρ : ∀ u, ι (ρ u) = ι u := fun u =>
    (hιfib _ _).2 ⟨g, Subtype.ext (hρ u).symm⟩
  let Gh : E ≃ₜ E := pullbackSelfHomeomorph (g := ι) (p₀ := lam) ρ hιρ
  have hiter : ∀ i z, ((Gh : E → E)^[i] z).1.1.1 = g ^ i • z.1.1.1 ∧
      ((Gh : E → E)^[i] z).1.2 = z.1.2 := fun i z => by
    induction i with
    | zero => exact ⟨(by rw [pow_zero, one_smul]; rfl), rfl⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ih.2⟩
      rw [pow_succ', mul_smul, ← ih.1]
      exact hρ _
  have hpow : ∀ i z, (Gh ^ i) z = (Gh : E → E)^[i] z := fun i z => by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Homeomorph.mul_apply, ih, Function.iterate_succ_apply']
  have hperiod : ∀ z, (Gh : E → E)^[P ^ a] z = z := fun z => Subtype.ext (Prod.ext
    (Subtype.ext (by rw [(hiter _ z).1, ← hg, pow_orderOf_eq_one, one_smul])) (hiter _ z).2)
  -- the part over a punctured tube is connected
  have hEpc : PathConnectedSpace E := by
    obtain ⟨e, r, ch, hr, hsub, he, hch, hproj, hrange⟩ :=
      exists_branchChart hf hflat hX hp h2 (0 : ℝ × ℝ)
    have : ContractibleSpace ↥(ball (0 : ℝ × ℝ) r) :=
      (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self hr⟩
    let W := ↥(e '' (ball (0 : ℝ × ℝ) r ×ˢ ball 0 r) \ range f)
    have : PathConnectedSpace W :=
      have := (FoxMilnor.punctured_product_homology ↥(ball (0 : ℝ × ℝ) r) hr).1
      (puncturedTubeHomeomorph he hsub).surjective.pathConnectedSpace
        (puncturedTubeHomeomorph he hsub).continuous
    let g₀ : C(W, ↥(range f)ᶜ) := ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩
    have := pathConnectedSpace_pullback_of_surjective_homology hq₀ g₀
      (bijective_incl_puncturedTube (ModuleCat.of ℤ ℤ) hf hflat hX he hr hsub 1).2
    -- a section over the tube upstairs
    let Y := ball (0 : ℝ × ℝ) r ×ˢ (planeSq ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    have hconv : Convex ℝ Y := by
      refine (convex_ball _ _).prod ?_
      rw [show planeSq ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 2)) r = ball (0 : ℂ) (√r) from by
        ext w
        simp [norm_planeSq, Real.lt_sqrt (norm_nonneg w)]]
      exact convex_ball _ _
    have hy₀ : ((0 : ℝ × ℝ), (0 : ℂ)) ∈ Y := ⟨mem_ball_self hr, by
      rw [mem_preimage, (planeSq_eq_zero_iff 0).2 rfl]
      exact mem_ball_self hr⟩
    have : ContractibleSpace ↥Y := hconv.contractibleSpace ⟨_, hy₀⟩
    have : LocallyPathConnectedSpace ↥Y :=
      (isOpen_ball.prod (isOpen_ball.preimage continuous_planeSq)).locallyPathConnectedSpace
    obtain ⟨u₀, hu₀⟩ := hq.surjective (ch ⟨_, hy₀⟩)
    obtain ⟨sec, ⟨-, hsec'⟩, -⟩ := hq.isCoveringMap.existsUnique_continuousMap_lifts
      ⟨ch, hch.continuous⟩ (⟨_, hy₀⟩ : ↥Y) u₀ hu₀
    have hmem : ∀ z : {z : W × E₀ // g₀ z.1 = q₀ z.2},
        Completion.ofCover (lam z.1.2) ∈ range ch := fun z => by
      rw [hrange, mem_preimage, Completion.proj_ofCover, hpl, ← z.2]
      exact z.1.1.2.1
    let hc : ↥Y ≃ₜ ↥(range ch) := hch.isEmbedding.toHomeomorph
    have hqs' : ∀ z, q (sec (hc.symm ⟨_, hmem z⟩)) = Completion.ofCover (lam z.1.2) := fun z =>
      (congrFun hsec' _).trans (congrArg Subtype.val (hc.apply_symm_apply ⟨_, hmem z⟩))
    let Φ : {z : W × E₀ // g₀ z.1 = q₀ z.2} → E := fun z =>
      ⟨(⟨sec (hc.symm ⟨_, hmem z⟩), _, (hqs' z).symm⟩, z.1.2),
        Completion.ofCover_injective ((hιq _).trans (hqs' z))⟩
    have hΦ : Continuous Φ := by
      refine ((Continuous.subtype_mk ?_ _).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _
      exact sec.continuous.comp (hc.symm.continuous.comp ((hι.continuous.comp
        (lam.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _))
    obtain ⟨z₀⟩ := (inferInstance : Nonempty {z : W × E₀ // g₀ z.1 = q₀ z.2})
    have : PathConnectedSpace ↥(q ⁻¹' range Completion.ofCover) :=
      isPathConnected_iff_pathConnectedSpace.1 hU₀
    have key : ∀ z : E, Joined z (Φ z₀) := fun z => by
      have hcov := @IsAddQuotientCoveringMap.isCoveringMap _ _ _ _ _ ℤ _ (evenTranslation E₀) hlam
      let γ : Path z.1.1 (Φ z₀).1.1 := PathConnectedSpace.somePath _ _
      have h0 : (γ.map ι.continuous).toContinuousMap 0 = lam z.1.2 :=
        (γ.map ι.continuous).source.trans z.2
      let Δ := hcov.liftPath (γ.map ι.continuous).toContinuousMap z.1.2 h0
      have hΔ : ∀ t, ι (γ t) = lam (Δ t) := fun t =>
        (congrFun (hcov.liftPath_lifts _ _ h0) t).symm
      have hend : lam (Δ 1) = lam z₀.1.2 := by
        rw [← hΔ, γ.target]
        exact (Φ z₀).2
      let z₁ : {z : W × E₀ // g₀ z.1 = q₀ z.2} := ⟨(z₀.1.1, Δ 1), by
        rw [z₀.2, ← hpl, ← hpl, hend]⟩
      have hsame : (Φ z₁).1.1 = (Φ z₀).1.1 := Subtype.ext (congrArg (fun y => sec (hc.symm y))
        (Subtype.ext (congrArg Completion.ofCover hend)))
      exact (joined_pullback_of_forall_eq γ Δ hΔ z (Φ z₁)
        (Prod.ext rfl (hcov.liftPath_zero _ _ h0).symm) (Prod.ext hsame rfl)).trans
          ((PathConnectedSpace.joined z₁ z₀).map hΦ)
    exact ⟨⟨Φ z₀⟩, fun z z' => (key z).trans (key z').symm⟩
  refine ⟨E, inferInstance, inferInstance, aE, πU, Gh, hπU, hEpc, fun z => rfl, fun z => rfl,
    hperiod, fun k => ?_⟩
  -- finite dimension
  have hZ := hf.isClosed_range
  have : LocallyPathConnectedSpace ↥(range f)ᶜ := hZ.isOpen_compl.locallyPathConnectedSpace
  let D : C(I × ↥(range f)ᶜ, ↥(range f)ᶜ) :=
    ⟨fun a => ⟨radialSqueeze (a.1, a.2.1), fun h => a.2.2 ((radialSqueeze_mem_iff hcone _ _).1 h)⟩,
      (radialSqueeze.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have hpclosed : IsClosedMap p := fun C hC => by
    have hsurj : Function.Surjective p := fun x =>
      (Nat.card_pos_iff.1 (by rw [h2 x]; norm_num)).1.elim fun (y : ↥(p ⁻¹' {x})) => ⟨y.1, y.2⟩
    rw [← (hp.isQuotientMap hsurj).isClosed_preimage]
    have h : p ⁻¹' (p '' C) = C ∪ T ⁻¹' C := by
      ext b
      refine ⟨fun ⟨c, hc, hcb⟩ => ?_, fun h => h.elim (fun h => ⟨b, h, rfl⟩)
        fun h => ⟨T b, h, hpT b⟩⟩
      rcases hfib c b hcb with rfl | rfl
      · exact Or.inl hc
      · exact Or.inr (by rwa [mem_preimage, hT])
    rw [h]
    exact hC.union (hC.preimage T.continuous)
  have hιclosed : IsClosedMap ι :=
    hE.symm.isClosedMap.comp (hq.isClosedMap_of_finite.restrictPreimage _)
  have hfin : ∀ x, ((p ∘ ι) ⁻¹' {x}).Finite := fun x => by
    refine (Set.Finite.biUnion (Nat.finite_of_card_ne_zero (by rw [h2 x]; norm_num) :
      Finite (p ⁻¹' {x})) fun b _ => ?_).subset
        (show (p ∘ ι) ⁻¹' {x} ⊆ ⋃ b ∈ p ⁻¹' {x}, ι ⁻¹' {b} from
          fun u hu => mem_biUnion (show ι u ∈ p ⁻¹' {x} from hu) rfl)
    obtain ⟨v, hv⟩ := hιsurj b
    exact (finite_range fun h : G => h • v).subset fun u hu =>
      (hιfib u v).1 ((show ι u = b from hu).trans hv.symm)
  have hr : IsCoveringMap (p ∘ ι) := isCoveringMap_iff_isCoveringMapOn_univ.2
    ((hpclosed.comp hιclosed).isCoveringMapOn_of_isLocalHomeomorphOn (fun x _ => hfin x)
      (hp.isLocalHomeomorph.comp hιcov.isLocalHomeomorph).isLocalHomeomorphOn)
  let eswap : E ≃ₜ {z : E₀ × ↥(q ⁻¹' range Completion.ofCover) // lam z.1 = ι z.2} :=
    (Homeomorph.prodComm _ _).subtype fun z => eq_comm
  have hιadd := IsQuotientCoveringMap.toAdditive (f := ι) G hιquot
  let _ := hιadd.pullbackAddAction lam
  have hswap : IsCoveringMap fun z : E => z.1.2 :=
    (IsAddQuotientCoveringMap.isCoveringMap _ (Additive G)
      (hιadd.pullback lam.continuous)).comp_homeomorph eswap
  refine finiteDimensional_cohomology_of_cyclic_covering (n := 4) (m := 2) (P := P) (a := a)
    (π := ⟨fun z : E => z.1.2, hswap.continuous⟩) (G := Gh) hZ
    (by rintro _ ⟨z, rfl⟩; exact hflat z) (isCompact_closedBall 0 2) D
    (fun y => Subtype.ext (radialSqueeze_zero _))
    (fun y => mem_closedBall_zero_iff.2 (norm_radialSqueeze_one_le _)) hq₀
    (nonempty_homology_one_compl_range_plane_addEquiv hf hflat hX)
    (fun k hk => subsingleton_homology_compl_range_plane hf hflat hX hk) hπU hr hfin hswap
    (fun x => ?_) (fun _ => rfl) (fun z z' hzz => ?_)
    (Homeomorph.ext fun z => (hpow _ z).trans (hperiod z)) (fun z i hi hia h => ?_) k
  · obtain ⟨u, hu⟩ := hιsurj (lam x)
    exact ⟨⟨(u, x), hu⟩, rfl⟩
  · obtain ⟨h, hh⟩ := (hιfib z'.1.1 z.1.1).1 (z'.2.trans ((congrArg lam hzz.symm).trans z.2.symm))
    obtain ⟨i, rfl⟩ := (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.2 (hgen h)
    refine ⟨i, Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)⟩
    · rw [hpow, (hiter i z).1]
      exact (congrArg Subtype.val hh).symm
    · rw [hpow, (hiter i z).2]
      exact hzz.symm
  · rw [hpow] at h
    have h' : g ^ i • z.1.1.1 = (1 : G) • z.1.1.1 :=
      ((hiter i z).1.symm.trans (congrArg (fun z : E => z.1.1.1) h)).trans (one_smul G _).symm
    exact (Nat.le_of_dvd hi (hg ▸ orderOf_dvd_of_pow_eq_one
      (IsCancelSMul.right_cancel _ _ _ h'))).not_gt hia

end BranchFree

end CassonGordon
