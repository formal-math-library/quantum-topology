/-
Dots on two like parallels and their exchange.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.SaddleLocal.Discharge
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.DotMotion
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.BareInjective
import Canon.Lasagna.SphereProduct.Proofs.CapCup.Space

/-!
# Dots on two like parallels and their exchange

In the `gl₂` homology of a cable the exchange of two parallels of one direction keeps every class
with the sum of the dots on the two.  Beside a born annulus this is the saddle relation; the zigzag
of this annulus with the cap of its strand and a parallel brings it to every class.

## Main results

* `StatementNotions.capCup_zigzag`: a bare annulus capped with a strand beside it.
* `StatementNotions.permMap_strandDot_add`: the sum of the dots on two like parallels.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set
open Lasagna FoamCat.KirbyColour

noncomputable section

namespace StatementNotions

variable {n : ℕ} {m : Fin n → ℕ} {i : Fin n} {k : (Fin n → ℕ) × (Fin n → ℕ)}
  {f : Parallel m ≃ Strand k} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {T : Knot.Tube L} {F : Type} [Field F] {A : Lasagna.Theory.{0} F 2}

section Alternating

variable (hI : ∀ K : SphereLink, A.IgnoresFraming K)
  (hfac : ∀ q, A.FactorsThroughSymmetricGroups T.toSphere q) (hf : IsTarget f)
  {E : Lasagna.Diagram (fun _ : Unit => cable T.toSphere (Lasagna.addPair k i))
    (cable T.toSphere (Lasagna.addPair k i))} (hE : IsCapCup T.toSphere i E)

include hI hfac hf hE

/-- **The zigzag at a target**: the annulus born beside the first parallel, capped with it. -/
theorem capCup_zigzag_of_target (hU : HasUniqueGeneratorShells A T) (hi : 0 < m i)
    {π : CablePerm (Lasagna.addPair k i)}
    (hπ : π.onStrands = Equiv.swap (Strand.old i (f ⟨i, ⟨0, hi⟩⟩)) (Strand.born k i true))
    (v : ⨁ d, A.space (cable T.toSphere k) d) :
    A.totalMap E (A.permMap (hfac _) π (A.bareMap T.toSphere k i v)) =
      A.bareMap T.toSphere k i v := by
  have hF : A.IgnoresSweptFields T.toSphere :=
    Theory.ignoresSweptFields_of_ignoresFraming hI T.toSphere
  obtain ⟨w, rfl⟩ := (targetMap T hfac hf).surjective v
  have hx := isExtendedTarget_extendTarget (j := 1) (i := i) hi f
  have hx₀ := isExtendedTarget_extendTarget (i := i) (Nat.zero_le (m i)) f
  have hs : (Strand.born k i true).direction = parallelSign 0 := by
    rw [Strand.direction_born]
    exact (pow_zero _).symm
  have h₁ := targetMap_trans (T := T) (A := A) hfac (hx.isTarget hf) (hx₀.isTarget hf) π fun a => by
    rw [hπ]
    exact (congrArg _ (pairImage_swap (f := f) (Nat.zero_le _) hi hs a).symm).trans
      (Equiv.swap_apply_self _ _ _)
  have h₂ : deathMap A T (Nat.zero_le (m i)) rfl (birthMap A T hi rfl w) = w :=
    LinearMap.congr_fun (deathMap_succ_comp_birthMap A T (Nat.zero_le _) hi rfl) w
  have h₃ := LinearMap.congr_fun (targetMap_comp_capCup hI hfac (Nat.zero_le _) hf hE)
    (birthMap A T hi rfl w)
  have h₄ := targetMap_birthMap hfac hF hU hi hf hx w
  rw [← h₄]
  refine (congrArg (A.totalMap E) (LinearMap.congr_fun h₁ _).symm).trans (h₃.symm.trans ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h₂, h₄]
  exact targetMap_birthMap hfac hF hU (Nat.zero_le (m i)) hf hx₀ w

/-- **A dot beside the pair passes the cobordism `⌣ ∘ ⌢`** at a target. -/
theorem totalMap_strandDot_of_target (a : Strand k) {p : ℤ × ℤ} (hp : Even p.1)
    (x : A.space roundUnknot p) (v : ⨁ d, A.space (cable T.toSphere (Lasagna.addPair k i)) d) :
    A.totalMap E (A.strandDot T.toSphere (Strand.old i a) x v) =
      A.strandDot T.toSphere (Strand.old i a) x (A.totalMap E v) := by
  obtain ⟨b, rfl⟩ := f.surjective a
  have hx₀ := (isExtendedTarget_extendTarget (i := i) (Nat.zero_le (m i)) f).isTarget hf
  obtain ⟨w, rfl⟩ := (targetMap T hfac hx₀).surjective v
  have hd := dotsAtTargets T hfac hp x _ _ _ hx₀ (newParallel i 0 b)
  have hb : extendTarget (Nat.zero_le (m i)) f (newParallel i 0 b) = Strand.old i (f b) :=
    pairImage_new (Nat.zero_le _) b
  rw [hb] at hd
  have h₁ := LinearMap.congr_fun (deathMap_comp_parallelDot (A := A) (T := T)
    (Nat.zero_le (m i)) b hp x) w
  have h₂ := LinearMap.congr_fun (parallelDot_comp_birthMap (A := A) (T := T)
    (Nat.zero_le (m i)) b hp x) (deathMap A T (Nat.zero_le _) rfl w)
  have h₃ := fun u => LinearMap.congr_fun (targetMap_comp_capCup hI hfac (Nat.zero_le _) hf hE) u
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h₁ h₂ h₃
  rw [← hd, ← h₃, ← h₃, ← hd, h₂, h₁]

end Alternating

/-- **Beside a strand of a cable of a tube in space** bare annuli are injective, the cap of the
strand and a like new one undoes them, and the dots of old strands pass the cobordism `⌣ ∘ ⌢`. -/
theorem capCup_zigzag (hI : ∀ K : SphereLink, A.IgnoresFraming K)
    (hfac : ∀ {M : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M} (S : Knot.Tube K) q,
      A.FactorsThroughSymmetricGroups S.toSphere q)
    (hU : ∀ {M : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M} (S : Knot.Tube K),
      HasUniqueGeneratorShells A S)
    (T : Knot.Tube L) {s : Bool} {Q : Strand k}
    (hQ : Q.1 = i ∧ Q.direction = (Strand.born k i s).direction)
    {E : Lasagna.Diagram (fun _ : Unit => cable T.toSphere (Lasagna.addPair k i))
      (cable T.toSphere (Lasagna.addPair k i))} (hE : IsCapCup T.toSphere i E)
    {π : CablePerm (Lasagna.addPair k i)}
    (hπ : π.onStrands = Equiv.swap (Strand.old i Q) (Strand.born k i s))
    (x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)) :
    Function.Injective (A.bareMap T.toSphere k i) ∧
      (∀ v, A.totalMap E (A.permMap (hfac T _) π (A.bareMap T.toSphere k i v)) =
        A.bareMap T.toSphere k i v) ∧
      ∀ a v, A.totalMap E (A.strandDot T.toSphere (Strand.old i a) x v) =
        A.strandDot T.toSphere (Strand.old i a) x (A.totalMap E v) := by
  have hF : ∀ {M : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M} (S : Knot.Tube K),
      A.IgnoresSweptFields S.toSphere := fun S =>
    Theory.ignoresSweptFields_of_ignoresFraming hI S.toSphere
  -- a narrow tube about each strand
  obtain ⟨M, K, S, m, j, ε, C, c, δ, p, α, hS, hC, hroom, hm, hj, hs, hα, hr⟩ :=
    exists_narrowTubes T k i s (some Q) fun R h => by
      rw [Option.mem_def, Option.some_inj] at h; exact h ▸ hQ
  obtain ⟨f, hf, hf'⟩ := exists_isTarget_of_le_one hm
  obtain ⟨C', hC', hCle⟩ := exists_norm_point_le (k := Lasagna.addPair k i)
  obtain ⟨P₁, e₁, e₀, hP₁, hP0, hP1, hball, he₁, hsq, hdot⟩ :=
    SubTube.exists_birth_square hS (hF T) α hα hj hs (C := max C C') (max_lt hC hC')
      (fun a => (SubTube.abs_re_place_le hS.pos (hS.dir_sq _) _).trans
        ((hroom a.1).trans (le_max_left _ _)))
      (fun a => (Complex.abs_re_le_norm _).trans ((hCle a).trans (le_max_right _ _))) (x := x)
  obtain ⟨P, e, hP, he, hcap⟩ := SubTube.exists_capCup_square hI hS hC hroom α hα hj hs
  have hee : e₁ = e.toLinearMap := by
    have h := hP.eq_permMap_comp (hfac T) hS
      (⟨fun a => ⟨(hP1 a).1, (hP1 a).2.1⟩, hP₁, hP0, fun a => (hP1 a).2.2, hball⟩ :
        SubTube.IsNarrowMotion ε c δ p (SubTube.birthImage α j i s) P₁) 1
        (fun a => CablePerm.onStrands_one _) he he₁
    rw [h, Theory.permMap_one]
    rfl
  subst hee
  -- the strand in its tube
  set r := α.symm Q with hrQ
  have hrj : r.1 = j := hr Q rfl
  obtain ⟨b, hbr⟩ := f.surjective r
  have hbj : b.1 = j := (hf' b).symm.trans ((congrArg Sigma.fst hbr).trans hrj)
  have hmj : 0 < m j := by
    have : 0 < m b.1 := Fin.pos b.2
    rwa [hbj] at this
  have hb : b = ⟨j, ⟨0, hmj⟩⟩ := parallel_ext hbj (by
    show (b.2 : ℕ) = 0
    have := b.2.isLt
    have := hm b.1
    omega)
  have hrdir : r.direction = 1 := by
    rcases h : r.2 with y | y
    · simp [Strand.direction, h]
    · exact y.elim0
  obtain ⟨τ, hτ⟩ := Strand.exists_cablePerm
    (Equiv.swap (Strand.old j r) (Strand.born (m, 0) j true))
    (swap_strand_spec (by rw [Strand.fst_old, Strand.fst_born, hrj])
      (by rw [Strand.direction_old, Strand.direction_born, hrdir]; rfl))
  obtain ⟨E₀, hE₀⟩ := exists_capCupDiagram S.toSphere (m, 0) j
  have hC₀ := fun v => LinearMap.congr_fun hsq v
  have hE := fun v => LinearMap.congr_fun (hcap E₀ E hE₀ hE) v
  have hπe := fun v => LinearMap.congr_fun (hP.comp_permMap (hfac T) (hfac S) hS hC hroom he τ π
    fun a => by
      rw [hπ, hτ, (SubTube.birthImage α j i s).injective.map_swap, SubTube.birthImage_old,
        SubTube.birthImage_born, hrQ, α.apply_symm_apply]
      cases s <;> rfl) v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hC₀ hE hπe hdot
  refine ⟨fun v w hvw => ?_, fun v => ?_, fun a v => ?_⟩
  · obtain ⟨v, rfl⟩ := e₀.surjective v
    obtain ⟨w, rfl⟩ := e₀.surjective w
    rw [← hC₀, ← hC₀] at hvw
    exact congrArg e₀ (injective_bareMap_of_target (hF S) hI hf hmj (e.injective hvw))
  · obtain ⟨v, rfl⟩ := e₀.surjective v
    rw [← hC₀, ← hπe, ← hE]
    exact congrArg e (capCup_zigzag_of_target hI (hfac S) hf hE₀ (hU S) hmj
      (by rw [hτ, ← hb, hbr]) v)
  · obtain ⟨v, rfl⟩ := e.surjective v
    have hd := fun v => LinearMap.congr_fun (hdot (Strand.old j (α.symm a))) v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, SubTube.birthImage_old,
      α.apply_symm_apply] at hd
    rw [← hd, ← hE, ← hE, ← hd]
    exact congrArg e (totalMap_strandDot_of_target hI (hfac S) hf hE₀ _ Even.zero x v)

/-- **The exchange of two like parallels keeps every class with the sum of their dots.** -/
theorem permMap_strandDot_add [CharZero F] (hA : A.IsKhRTwo)
    {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hx : A.IsDot x) (T : Knot.Tube L)
    (hfac : ∀ q, A.FactorsThroughSymmetricGroups T.toSphere q) {a b : Strand k} (hab : a ≠ b)
    (h₁ : a.1 = b.1) (hd : a.direction = b.direction) {σ : CablePerm k}
    (hσ : ∀ c, σ.onStrands c = Equiv.swap a b c) (v : ⨁ d, A.space (cable T.toSphere k) d) :
    A.permMap (hfac k) σ (A.strandDot T.toSphere a x v + A.strandDot T.toSphere b x v) =
      A.strandDot T.toSphere a x v + A.strandDot T.toSphere b x v := by
  obtain ⟨_, -, hcap⟩ := exists_isHandleValue hA
  obtain ⟨s, hs⟩ : ∃ s, a.direction = (Strand.born k a.1 s).direction := by
    rcases a.direction_eq with h | h
    · exact ⟨true, by rw [h, Strand.direction_born]; rfl⟩
    · exact ⟨false, by rw [h, Strand.direction_born]; rfl⟩
  -- the exchanges with the new strand
  have hex : ∀ c : Strand k, c.1 = a.1 → c.direction = a.direction →
      ∃ π : CablePerm (Lasagna.addPair k a.1),
        π.onStrands = Equiv.swap (Strand.old a.1 c) (Strand.born k a.1 s) := fun c hc hcd => by
    obtain ⟨π, hπ⟩ := Strand.exists_cablePerm
      (Equiv.swap (Strand.old a.1 c) (Strand.born k a.1 s))
      (swap_strand_spec (by rw [Strand.fst_old, Strand.fst_born, hc])
        (by rw [Strand.direction_old, hcd, hs]))
    exact ⟨π, hπ⟩
  obtain ⟨π₁, hπ₁⟩ := hex a rfl rfl
  obtain ⟨π₂, hπ₂⟩ := hex b h₁.symm hd.symm
  obtain ⟨E, hE⟩ := exists_capCupDiagram T.toSphere k a.1
  obtain ⟨hinj, hzig, hdot⟩ := capCup_zigzag hA.ignoresFraming
    (fun S => hA.factorsThroughSymmetricGroups S.toSphere)
    (fun S => hasUniqueGeneratorShells_of_cap hA hcap S) T (Q := b) ⟨h₁.symm, hd.symm.trans hs⟩ hE
    hπ₂ x
  -- the exchange of the two strands after the birth
  have hπ₃ : ∀ c, (σ.withPair a.1).onStrands c =
      Equiv.swap (Strand.old a.1 a) (Strand.old a.1 b) c := fun c => by
    rcases Strand.old_or_born c with ⟨c, rfl⟩ | ⟨t, rfl⟩
    · rw [(σ.withPair_spec a.1).1, hσ, Strand.old_injective.map_swap]
    · rw [CablePerm.withPair_onStrands_born,
        Equiv.swap_apply_of_ne_of_ne (Strand.old_ne_born _ _).symm (Strand.old_ne_born _ _).symm]
  have hcomm : σ.withPair a.1 * π₂ = π₂ * π₁ := CablePerm.ext_onStrands fun c => by
    rw [CablePerm.onStrands_mul, CablePerm.onStrands_mul, hπ₁, π₂.onStrands.injective.map_swap,
      hπ₂, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
        (fun e => hab (Strand.old_injective e)) (Strand.old_ne_born _ _), hπ₃]
  -- the saddle relation
  obtain ⟨β, D, hβ, hD, -⟩ := A.exists_braid_strandDot (T := T.toSphere) π₁
  have h₀ := LinearMap.congr_fun (hA.hasSaddleRelation hx T.toSphere k a s β D hs hD
    (by rw [hβ, hπ₁])) v
  rw [Theory.totalMap_eq_permMap hfac hD, hβ] at h₀
  simp only [LinearMap.comp_apply, LinearMap.add_apply] at h₀
  set w := A.bareMap T.toSphere k a.1 v with hw
  have h₁ : A.permMap (hfac _) π₂ (A.strandDot T.toSphere (Strand.born k a.1 s) x w +
      A.strandDot T.toSphere (Strand.old a.1 a) x w) =
        A.strandDot T.toSphere (Strand.old a.1 b) x (A.permMap (hfac _) π₂ w) +
          A.strandDot T.toSphere (Strand.old a.1 a) x (A.permMap (hfac _) π₂ w) := by
    rw [map_add, Theory.permMap_strandDot hfac _ _ Even.zero x,
      Theory.permMap_strandDot hfac _ _ Even.zero x, hπ₂, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (fun e => hab (Strand.old_injective e)) (Strand.old_ne_born _ _)]
  have h₂ := congrArg (fun σ => A.permMap (hfac _) σ (A.strandDot T.toSphere
    (Strand.born k a.1 s) x w + A.strandDot T.toSphere (Strand.old a.1 a) x w)) hcomm
  simp only [Theory.permMap_mul_apply hfac, h₀, h₁] at h₂
  -- the cap brings it to the old strands
  obtain ⟨β', D', hD', hold, hborn, hU⟩ := hE.exists_braid_comm hA.ignoresFraming σ
  have hβ' : β'.perm = σ.withPair a.1 := CablePerm.ext_onStrands fun c => by
    rcases Strand.old_or_born c with ⟨c, rfl⟩ | ⟨t, rfl⟩
    · rw [hold, (σ.withPair_spec a.1).1]
    · rw [hborn, CablePerm.withPair_onStrands_born]
  rw [Theory.totalMap_eq_permMap hfac hD', hβ'] at hU
  have h₃ := congrArg (A.totalMap E) h₂
  rw [← LinearMap.comp_apply, ← hU, LinearMap.comp_apply, map_add, hdot, hdot, hzig] at h₃
  have hC := fun c => LinearMap.congr_fun (A.bareMap_comp_strandDot (T := T.toSphere) a.1 c
    Even.zero x) v
  simp only [LinearMap.comp_apply] at hC
  rw [← hC, ← hC, ← map_add, Theory.permMap_bareMap hfac] at h₃
  rw [add_comm]
  exact hinj h₃

end StatementNotions

end
