/-
The exchanges of the parallels of a cable of a tube in space, in cables of narrow tubes.
-/
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.SwapMaps
import Canon.Lasagna.SphereProduct.Proofs.CapCup.Braids
import Canon.Lasagna.SphereProduct.Proofs.CapCup.Components
import Canon.Lasagna.SphereProduct.Proofs.CapCup.NarrowTubes
import Canon.Lasagna.SphereProduct.Proofs.CapCup.StillFold
import Canon.Models.StatementNotions.CapCup

/-!
# The exchanges for tubes in space

About the strands of a cable lie narrow tubes, one each, running along them.  The cobordism
`⌣ ∘ ⌢` of the last pair of a component is that of two neighbours among the parallels of a narrow
tube.

## Main results

* `FoamCat.KirbyColour.exists_narrowTubes`: the narrow tubes.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set
open Lasagna (Strand CablePerm Diagram SphereLink cable)
open Lasagna.Shape
open Lasagna.SubTube (IsSubTube)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {k : (Fin n → ℕ) × (Fin n → ℕ)}

/-- No strand runs along the component itself. -/
theorem re_point_ne_zero (R : Strand k) : R.point.re ≠ 0 := by
  obtain ⟨i, y | y⟩ := R <;> simp [Strand.point, (Strand.copyRadius_pos _).ne']

/-- **Narrow tubes about the strands of a cable**, with one parallel each, and an empty one.  One of
them, on the component `i`, is marked: that of a given strand, or the empty one. -/
theorem exists_narrowTubes (T : Knot.Tube L) (k : (Fin n → ℕ) × (Fin n → ℕ)) (i : Fin n) (s : Bool)
    (x : Option (Strand k))
    (hx : ∀ R ∈ x, R.1 = i ∧ R.direction = (Strand.born k i s).direction) :
    ∃ (M : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M) (S : Knot.Tube K) (m : Fin M → ℕ)
      (j₀ : Fin M) (ε C : ℝ) (c : Fin M → Fin n) (δ p : Fin M → ℝ)
      (α : Strand ((m, 0) : (Fin M → ℕ) × (Fin M → ℕ)) ≃ Strand k),
      IsSubTube T.toSphere S.toSphere ε c δ p ∧ C < 1 ∧ (∀ j, |p j| + 2 * ε ≤ C) ∧
      (∀ j, m j ≤ 1) ∧ c j₀ = i ∧ (δ j₀ = if s then 1 else -1) ∧
      (∀ a, (α a).1 = c a.1 ∧ (α a).direction = δ a.1 * a.direction) ∧
      ∀ R ∈ x, (α.symm R).1 = j₀ := by
  set M := Fintype.card (Option (Strand k))
  let u : Option (Strand k) ≃ Fin M := Fintype.equivFin (Option (Strand k))
  let c : Fin M → Fin n := fun j => (u.symm j).elim i fun R => R.1
  let δ : Fin M → ℝ := fun j => (u.symm j).elim (if s then 1 else -1) Strand.direction
  let p : Fin M → ℝ := fun j => (u.symm j).elim 0 fun R => R.point.re
  let m : Fin M → ℕ := fun j => (u.symm j).elim 0 fun _ => 1
  obtain ⟨C, hC, hCle⟩ := Lasagna.exists_norm_point_le (k := Lasagna.addPair k i)
  have hpl := Lasagna.Shape.isPlaced_cable T.toSphere k
  obtain ⟨ε, hε, K, S, hS⟩ := Lasagna.SubTube.exists_subTube T c δ p
    (fun j => by
      simp only [δ]
      rcases u.symm j with _ | R
      · cases s <;> norm_num
      · exact hpl.dir_sq R)
    (fun j j' h h' => u.symm.injective (by
      simp only [c, p] at h h'
      generalize u.symm j = a at h h' ⊢
      generalize u.symm j' = b at h h' ⊢
      rcases a with _ | R <;> rcases b with _ | R'
      · rfl
      · exact (re_point_ne_zero R' h'.symm).elim
      · exact (re_point_ne_zero R h').elim
      · exact congrArg some (Strand.point_injective h (Complex.ext h' (by
          rw [point_im, point_im])))))
    (η := (1 - C) / 4) (by linarith)
  -- the strands and the narrow tubes
  let g : Strand k → Strand ((m, 0) : (Fin M → ℕ) × (Fin M → ℕ)) := fun R =>
    ⟨u (some R), .inl ⟨0, by simp [m]⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun R R' h => Option.some_injective _ (u.injective (congrArg Sigma.fst h)), ?_⟩
    rintro ⟨j, ⟨y, hy⟩ | ⟨y, hy⟩⟩
    · obtain ⟨a, rfl⟩ := u.surjective j
      have hy' : y < m (u a) := hy
      rcases a with _ | R
      · simp [m] at hy'
      · obtain rfl : y = 0 := by simpa [m] using hy'
        exact ⟨R, rfl⟩
    · exact absurd hy (Nat.not_lt_zero y)
  let α := (Equiv.ofBijective g hg).symm
  have hα : ∀ R, α.symm R = g R := fun _ => rfl
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hCle (Strand.born k i true))
  refine ⟨M, K, S, m, u x, ε, (1 + C) / 2, c, δ, p, α, hS, by linarith, fun j => ?_, fun j => ?_,
    ?_, ?_, fun a => ?_, fun R hR => ?_⟩
  · have : |p j| ≤ C := by
      simp only [p]
      rcases u.symm j with _ | R
      · simpa using hC0
      · have := (Complex.abs_re_le_norm _).trans (hCle (Strand.old i R))
        rwa [Strand.point_old] at this
    linarith
  · simp only [m]
    rcases u.symm j with _ | R <;> simp
  · simp only [c, Equiv.symm_apply_apply]
    rcases x with _ | R
    · rfl
    · exact (hx R rfl).1
  · simp only [δ, Equiv.symm_apply_apply]
    rcases x with _ | R
    · rfl
    · exact (hx R rfl).2.trans (Strand.direction_born s)
  · obtain ⟨R, rfl⟩ := α.symm.surjective a
    rw [α.apply_symm_apply, hα]
    simp [c, δ, g, Strand.direction]
  · rw [Option.mem_def] at hR
    subst hR
    rfl

variable {R : Type} [Field R] {A : Lasagna.Theory.{0} R 2}

/-- The exchange of two like strands keeps components and directions. -/
theorem swap_strand_spec {a b : Strand k} (h : a.1 = b.1) (hd : a.direction = b.direction)
    (c : Strand k) :
    (Equiv.swap a b c).1 = c.1 ∧ (Equiv.swap a b c).direction = c.direction := by
  rcases eq_or_ne c a with rfl | ha
  · rw [Equiv.swap_apply_left]; exact ⟨h.symm, hd.symm⟩
  rcases eq_or_ne c b with rfl | hb
  · rw [Equiv.swap_apply_right]; exact ⟨h, hd⟩
  · rw [Equiv.swap_apply_of_ne_of_ne ha hb]; exact ⟨rfl, rfl⟩

/-- One parallel of each tube, directed like it. -/
theorem exists_isTarget_of_le_one {M : ℕ} {m : Fin M → ℕ} (hm : ∀ j, m j ≤ 1) :
    ∃ f : Parallel m ≃ Strand ((m, 0) : (Fin M → ℕ) × (Fin M → ℕ)), IsTarget f ∧
      ∀ a, (f a).1 = a.1 := by
  refine ⟨⟨fun a => ⟨a.1, .inl a.2⟩, fun a => ⟨a.1, a.2.elim id fun y => y.elim0⟩, fun a => rfl,
    ?_⟩, fun a => ⟨rfl, ?_⟩, fun _ => rfl⟩
  · rintro ⟨j, y | y⟩
    · rfl
    · exact y.elim0
  · have := a.2.isLt
    have := hm a.1
    have h0 : (a.2 : ℕ) = 0 := by omega
    rw [h0]
    exact (pow_zero _).symm

/-- **The cobordism `⌣ ∘ ⌢` of the last pair of a cable is that of two neighbours in a narrow
tube**, and the exchange of a parallel of the pair with a like one that of the outer two of
three. -/
theorem exists_narrowCable (hI : ∀ K : SphereLink, A.IgnoresFraming K)
    (hfac : ∀ {M : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M} (S : Knot.Tube K) q,
      A.FactorsThroughSymmetricGroups S.toSphere q)
    (T : Knot.Tube L) (i : Fin n) (s : Bool) (x : Option (Strand k))
    (hx : ∀ R ∈ x, R.1 = i ∧ R.direction = (Strand.born k i s).direction)
    {E : Diagram (fun _ : Unit => cable T.toSphere (Lasagna.addPair k i))
      (cable T.toSphere (Lasagna.addPair k i))} (hE : StatementNotions.IsCapCup T.toSphere i E) :
    ∃ (M : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M) (S : Knot.Tube K) (m : Fin M → ℕ)
      (j : Fin M) (e : (⨁ d, A.space (framedCable S (addPair m j)) d) ≃ₗ[R]
        ⨁ d, A.space (cable T.toSphere (Lasagna.addPair k i)) d),
      e.toLinearMap ∘ₗ (birthMap A S (Nat.zero_le (m j)) rfl ∘ₗ
        deathMap A S (Nat.zero_le (m j)) rfl) = A.totalMap E ∘ₗ e.toLinearMap ∧
      ∀ Q ∈ x, ∃ hm : m j = 1, ∀ π : CablePerm (Lasagna.addPair k i),
        π.onStrands = Equiv.swap (Strand.old i Q) (Strand.born k i s) →
          e.toLinearMap ∘ₗ (swapMap (addPair m j) j S (hfac S) 0 2 (by simp [addPair])
            (by simp [addPair, hm]) rfl).toLinearMap =
              A.permMap (hfac T _) π ∘ₗ e.toLinearMap := by
  obtain ⟨M, K, S, m, j, ε, C, c, δ, p, α, hS, hC, hroom, hm, hj, hs, hα, hQ⟩ :=
    exists_narrowTubes T k i s x hx
  obtain ⟨f, hf, hf'⟩ := exists_isTarget_of_le_one hm
  have hj0 : 0 ≤ m j := Nat.zero_le _
  -- the alternating cable and the sorted one
  obtain ⟨E₀, hE₀⟩ := StatementNotions.exists_capCupDiagram S.toSphere (m, 0) j
  have h₁ := targetMap_comp_capCup hI (hfac S) hj0 hf hE₀
  -- the narrow tubes and the tube
  obtain ⟨P, e, hP, he, h₂⟩ := Lasagna.SubTube.exists_capCup_square hI hS hC hroom α hα hj hs
  have hg := (isExtendedTarget_extendTarget hj0 f).isTarget hf
  refine ⟨M, K, S, m, j, (targetMap S (hfac S) hg).trans e, ?_, fun Q hQx => ?_⟩
  · refine LinearMap.ext fun v => ?_
    have h₁ := congrArg e (LinearMap.congr_fun h₁ v)
    exact h₁.trans (LinearMap.congr_fun (h₂ E₀ E hE₀ hE) _)
  · set r := α.symm Q
    have hr : r.1 = j := hQ Q hQx
    obtain ⟨b, hbr⟩ := f.surjective r
    have hbj : b.1 = j := (hf' b).symm.trans ((congrArg Sigma.fst hbr).trans hr)
    have hmj : m j = 1 := le_antisymm (hm j) (by
      have : 0 < m b.1 := Fin.pos b.2
      rwa [hbj] at this)
    refine ⟨hmj, fun π hπ => ?_⟩
    -- the exchange in the narrow tube
    have hrdir : r.direction = 1 := by
      rcases h : r.2 with y | y
      · simp [Strand.direction, h]
      · exact y.elim0
    obtain ⟨τ, hτ⟩ := Strand.exists_cablePerm
      (Equiv.swap (Strand.old j r) (Strand.born (m, 0) j true))
      (swap_strand_spec (by rw [Strand.fst_old, Strand.fst_born, hr])
        (by rw [Strand.direction_old, Strand.direction_born, hrdir]; rfl))
    have h₃ := hP.comp_permMap (hfac T) (hfac S) hS hC hroom he τ π fun a => by
      rw [hπ, hτ, (Lasagna.SubTube.birthImage α j i s).injective.map_swap,
        Lasagna.SubTube.birthImage_old, Lasagna.SubTube.birthImage_born, α.apply_symm_apply]
      cases s <;> rfl
    have h₄ : (targetMap S (hfac S) hg).toLinearMap ∘ₗ (swapMap (addPair m j) j S (hfac S) 0 2
        (by simp [addPair]) (by simp [addPair, hmj]) rfl).toLinearMap =
          A.permMap (hfac S _) τ ∘ₗ (targetMap S (hfac S) hg).toLinearMap := by
      have hk : Lasagna.addPair (m, 0) j = halves (addPair m j) := by
        rw [halves_addPair]
        congr 1
        refine Prod.ext (funext fun l => ?_) (funext fun l => ?_) <;> have := hm l <;>
          simp only [halves, Pi.zero_apply] <;> omega
      have h0 : extendTarget hj0 f ⟨j, ⟨0, by simp [addPair]⟩⟩ = Strand.born (m, 0) j true :=
        isExtendedTarget_extendTarget hj0 f (.inr true)
      have h2 : extendTarget hj0 f ⟨j, ⟨2, by simp [addPair, hmj]⟩⟩ = Strand.old j r := by
        have h := isExtendedTarget_extendTarget hj0 f (.inl b)
        have e : pairEquiv hj0 (.inl b) = ⟨j, ⟨2, by simp [addPair, hmj]⟩⟩ := by
          have hb0 : (b.2 : ℕ) = 0 := by have := b.2.isLt; have := hm b.1; omega
          exact parallel_ext hbj (by
            show newNumber j 0 b = 2
            simp [newNumber, skipPair, hbj, hb0])
        rw [e] at h
        rw [h, ← hbr]
        rfl
      refine LinearMap.ext fun v => ?_
      refine (targetMap_parallelPerm (hfac S) _ hk hg v).trans ?_
      refine LinearMap.congr_fun (targetMap_trans (hfac S) hg _ τ fun a => ?_) v
      rw [hτ, Equiv.trans_apply, swapParallel, (extendTarget hj0 f).injective.map_swap, h0, h2,
        Equiv.swap_comm]
    refine LinearMap.ext fun v => ?_
    have h₄ := congrArg e (LinearMap.congr_fun h₄ v)
    exact h₄.trans (LinearMap.congr_fun h₃ _)

end FoamCat.KirbyColour

namespace StatementNotions

open FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {R : Type} [Field R]
  {A : Lasagna.Theory.{0} R 2}

/-- A diagram acts by its maps on all bidegrees together. -/
theorem ActsBy.totalMap_of {S : SphereLink} {E : Diagram (fun _ : Unit => S) S}
    {f : ∀ d, Module.End R (A.space S d)} (h : ActsBy A E f) (d : ℤ × ℤ) (v : A.space S d) :
    A.totalMap E (DirectSum.of (fun p => A.space S p) d v) =
      DirectSum.of (fun p => A.space S p) d (f d v) := by
  rw [Lasagna.Theory.totalMap_of]
  exact h d v

/-- **The Coxeter relations of the exchanges for a tube in space**, given the value of a closed
annulus and the braid relation of three parallels. -/
theorem exchangeRelations_toSphere (hI : ∀ K : SphereLink, A.IgnoresFraming K)
    (hfac : ∀ {M : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M} (S : Knot.Tube K) q,
      A.FactorsThroughSymmetricGroups S.toSphere q)
    (hcircle : ∀ {M : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M} (S : Knot.Tube K)
      (m : Fin M → ℕ) (j : Fin M), deathMap A S (Nat.zero_le (m j)) rfl ∘ₗ
        birthMap A S (Nat.zero_le (m j)) (rfl : addPair m j = addPair m j) =
          (2 : R) • LinearMap.id)
    (hcore : ∀ {M : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M} (S : Knot.Tube K)
      (m : Fin M → ℕ) (j : Fin M) (hm : m j = 1),
      let s : Module.End R (⨁ d, A.space (framedCable S (addPair m j)) d) :=
        (swapMap (addPair m j) j S (hfac S) 0 2 (by simp [addPair]) (by simp [addPair, hm])
          rfl).toLinearMap
      let U : Module.End R (⨁ d, A.space (framedCable S (addPair m j)) d) :=
        birthMap A S (Nat.zero_le (m j)) rfl ∘ₗ deathMap A S (Nat.zero_le (m j)) rfl
      s * (1 - U) * s = (1 - U) * s * (1 - U))
    (T : Knot.Tube L) : ExchangeRelations A T.toSphere := by
  -- the value of a closed annulus
  have circle : ∀ {k : (Fin n → ℕ) × (Fin n → ℕ)} {i : Fin n}
      {E : Diagram (fun _ : Unit => cable T.toSphere (Lasagna.addPair k i))
        (cable T.toSphere (Lasagna.addPair k i))}, IsCapCup T.toSphere i E →
      ∀ v, A.totalMap E (A.totalMap E v) = A.totalMap E v + A.totalMap E v := by
    intro k i E hE v
    obtain ⟨M, K, S, m, j, e, he, -⟩ := exists_narrowCable hI hfac T i true none
      (fun _ h => absurd h (by simp)) hE
    obtain ⟨v, rfl⟩ := e.surjective v
    have h := fun v => (LinearMap.congr_fun he v).symm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
    have h2 := fun v => LinearMap.congr_fun (hcircle S m j) v
    simp only [LinearMap.comp_apply, two_smul, LinearMap.add_apply, LinearMap.id_apply] at h2
    rw [h, h, h2, map_add, map_add]
  -- the braid relation
  have braid : ∀ {k : (Fin n → ℕ) × (Fin n → ℕ)} {i : Fin n} (s : Bool) (Q : Strand k)
      (_ : Q.1 = i ∧ Q.direction = (Strand.born k i s).direction)
      {E : Diagram (fun _ : Unit => cable T.toSphere (Lasagna.addPair k i))
        (cable T.toSphere (Lasagna.addPair k i))}, IsCapCup T.toSphere i E →
      ∀ π : CablePerm (Lasagna.addPair k i),
        π.onStrands = Equiv.swap (Strand.old i Q) (Strand.born k i s) →
          A.permMap (hfac T _) π * (1 - A.totalMap E) * A.permMap (hfac T _) π =
            (1 - A.totalMap E) * A.permMap (hfac T _) π * (1 - A.totalMap E) := by
    intro k i s Q hQ E hE π hπ
    obtain ⟨M, K, S, m, j, e, he, hsw⟩ := exists_narrowCable hI hfac T i s (some Q)
      (fun R h => by rw [Option.mem_def, Option.some_inj] at h; exact h ▸ hQ) hE
    obtain ⟨hm, hsw⟩ := hsw Q rfl
    have h := fun v => (LinearMap.congr_fun he v).symm
    have h' := fun v => (LinearMap.congr_fun (hsw π hπ) v).symm
    have hc := fun v => congrArg e (LinearMap.congr_fun (hcore S m j hm) v)
    refine LinearMap.ext fun v => ?_
    obtain ⟨v, rfl⟩ := e.surjective v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.End.mul_apply,
      LinearMap.sub_apply, Module.End.one_apply, map_sub] at h h' hc ⊢
    simpa only [h, h', map_sub] using hc v
  have hof := fun (c : (Fin n → ℕ) × (Fin n → ℕ)) d =>
    DirectSum.of_injective (β := fun p => A.space (cable T.toSphere c) p) d
  refine ⟨?_, ?_, fun hij => IsCapCupMap.comm hij, ?_, ?_⟩
  · rintro _ i _ ⟨E, f, hE, hf⟩
    funext d
    refine LinearMap.ext fun v => hof _ d ?_
    have h := circle hE (DirectSum.of _ d v)
    rw [hf.totalMap_of, hf.totalMap_of, ← map_add] at h
    exact h
  · rintro _ i σ _ g a b ha hb hσ hσ' ⟨E, f, hE, hf⟩ ⟨β, D, rfl, hD, hg⟩
    rename_i c
    have hnum := Strand.addPair_self c i
    have h := IsCapCup.totalMap_comm hI (hfac T _) hE hD fun s => by
      cases s
      · have : Strand.born c i false = ⟨i, .inr b⟩ :=
          congrArg (fun y => (⟨i, .inr y⟩ : Strand (Lasagna.addPair c i)))
            (Fin.ext (by simp only; omega))
        rw [this]
        exact congrArg (fun y => (⟨i, .inr y⟩ : Strand (Lasagna.addPair c i))) hσ'
      · have : Strand.born c i true = ⟨i, .inl a⟩ :=
          congrArg (fun y => (⟨i, .inl y⟩ : Strand (Lasagna.addPair c i)))
            (Fin.ext (by simp only; omega))
        rw [this]
        exact congrArg (fun y => (⟨i, .inl y⟩ : Strand (Lasagna.addPair c i))) hσ
    funext d
    refine LinearMap.ext fun v => hof _ d ?_
    have h := LinearMap.congr_fun h (DirectSum.of _ d v)
    simpa only [LinearMap.comp_apply, hf.totalMap_of, hg.totalMap_of, Pi.mul_apply,
      Module.End.mul_apply] using h
  all_goals
    rintro _ i _ g a b hab hb ⟨E, f, hE, hf⟩ ⟨β, D, hβ, hD, hg⟩
    rename_i c
    have hnum := Strand.addPair_self c i
    funext d
    refine LinearMap.ext fun v => hof _ d ?_
  · have h := braid (i := i) true (⟨i, .inl ⟨a, by omega⟩⟩ : Strand c) ⟨rfl, rfl⟩ hE β.perm (by
      rw [hβ, Lasagna.onStrands_mulSingle_swap_inl]
      refine congrArg₂ Equiv.swap rfl
        (congrArg (fun y => (⟨i, .inl y⟩ : Strand (Lasagna.addPair c i))) (Fin.ext ?_))
      simp only
      omega)
    rw [← Lasagna.Theory.totalMap_eq_permMap (hfac T) hD] at h
    have h := LinearMap.congr_fun h (DirectSum.of _ d v)
    simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
      hf.totalMap_of, hg.totalMap_of] at h
    simpa only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Module.End.mul_apply, LinearMap.sub_apply,
      Module.End.one_apply, map_sub] using h
  · have h := braid (i := i) false (⟨i, .inr ⟨a, by omega⟩⟩ : Strand c) ⟨rfl, rfl⟩ hE β.perm (by
      rw [hβ, Lasagna.onStrands_mulSingle_swap_inr]
      refine congrArg₂ Equiv.swap rfl
        (congrArg (fun y => (⟨i, .inr y⟩ : Strand (Lasagna.addPair c i))) (Fin.ext ?_))
      simp only
      omega)
    rw [← Lasagna.Theory.totalMap_eq_permMap (hfac T) hD] at h
    have h := LinearMap.congr_fun h (DirectSum.of _ d v)
    simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
      hf.totalMap_of, hg.totalMap_of] at h
    simpa only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Module.End.mul_apply, LinearMap.sub_apply,
      Module.End.one_apply, map_sub] using h

end StatementNotions

end
