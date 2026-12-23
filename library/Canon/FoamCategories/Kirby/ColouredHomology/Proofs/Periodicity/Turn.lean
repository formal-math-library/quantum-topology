/-
A turn gives transfers.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Scalars
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Transfer
import Canon.Lemmas.FoamCategories.Kirby.CablingRelations.Periodicity.SignPotential

/-!
# Transfers from turns

Rescaled by a potential for its scalars on dotted annuli a turn commutes with these wherever no
composite of them vanishes; elsewhere both worlds see nothing modulo the kept relators.  So the
rescaled turn and its inverse are transfers, and the cabled homologies at a class and at the class
with one copy turned are isomorphic, the pieces moved by the shift of the turn.

## Main results

* `Lasagna.nonempty_gradedPiece_equiv_of_isTurn`: periodicity across one turn.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set FoamCat.KirbyColour.Periodicity

noncomputable section

namespace Lasagna

variable {F : Type} [Field F] {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {A : Theory.{0} F 2} {T : Knot.Tube L} {α : Fin m → ℤ} {i : Fin m}

/-- The class with one copy of the `i`-th component turned. -/
abbrev turnClass (α : Fin m → ℤ) (i : Fin m) : Fin m → ℤ := α - Pi.single i 2

/-- A cable with the first copy turned. -/
abbrev flipMult (k : Multiplicity α) (h : 1 ≤ k.1.1 i) : Multiplicity (turnClass α i) :=
  ⟨flipIndex i k.1, fun j => by
    have := k.2 j
    rcases eq_or_ne j i with rfl | hj
    · simp [turnClass, flipIndex]
      omega
    · simp [turnClass, flipIndex, hj]
      omega⟩

/-- A cable with the turned copy turned back. -/
abbrev unflipMult (l : Multiplicity (turnClass α i)) (h : 1 ≤ l.1.2 i) : Multiplicity α :=
  ⟨unflipIndex i l.1, fun j => by
    have := l.2 j
    rcases eq_or_ne j i with rfl | hj
    · simp [turnClass, unflipIndex] at *
      omega
    · simp [turnClass, unflipIndex, hj] at *
      omega⟩

theorem one_le_unflipMult (l : Multiplicity (turnClass α i)) (h : 1 ≤ l.1.2 i) :
    1 ≤ (unflipMult l h).1.1 i := by
  simp [unflipIndex]

theorem one_le_flipMult (k : Multiplicity α) (h : 1 ≤ k.1.1 i) : 1 ≤ (flipMult k h).1.2 i := by
  simp [flipIndex]

/-- Equal cables have one homology. -/
def spacesCongr (A : Theory.{0} F 2) (T : Knot.Tube L) {k l : (Fin m → ℕ) × (Fin m → ℕ)}
    (e : k = l) : CableSpaces A T k ≃ₗ[F] CableSpaces A T l :=
  e ▸ LinearEquiv.refl F _

/-- The classes of one cable are told apart in the sum. -/
theorem lev_injective (k : Multiplicity α) :
    Function.Injective (lev (A := A) (T := T) k) := by
  classical
  intro v w h
  refine DFinsupp.ext fun d => ?_
  have key : DirectSum.component F (Multiplicity α × (ℤ × ℤ))
      (fun q => A.space (cable T q.1.1) q.2) (k, d) ∘ₗ lev k =
      DirectSum.component F (ℤ × ℤ) (fun q => A.space (cable T k.1) q) d := by
    refine DirectSum.linearMap_ext F fun q => LinearMap.ext fun u => ?_
    simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, lev_of]
    rcases eq_or_ne q d with rfl | hq
    · rw [← DirectSum.lof_eq_of F, ← DirectSum.lof_eq_of F]
      simp
    · rw [show DirectSum.component F _ _ (k, d) (DirectSum.of
          (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (k, q) u) = 0 from
        DirectSum.of_eq_of_ne _ _ _ fun e => hq (congrArg Prod.snd e).symm,
        show DirectSum.component F _ _ d (DirectSum.of (fun q => A.space (cable T k.1) q) q u) = 0
          from DirectSum.of_eq_of_ne _ _ _ (Ne.symm hq)]
  exact (LinearMap.congr_fun key v).symm.trans
    ((congrArg (DirectSum.component F _ _ (k, d)) h).trans (LinearMap.congr_fun key w))

variable (hfac : ∀ k, A.FactorsThroughSymmetricGroups T k)
  {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}

/-- Dotted annuli on the sum commute. -/
theorem commute_raiseEnd (j l : Fin m) :
    Commute (raiseEnd (A := A) (T := T) (α := α) j x) (raiseEnd l x) := by
  rcases eq_or_ne j l with rfl | hne
  · exact Commute.refl _
  refine LinearMap.ext fun y => ?_
  induction y using cableSum_induction with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hlev k v =>
    simp only [Module.End.mul_apply, raiseEnd_lev]
    exact lev_congr (k := (k.raise l).raise j) (l := (k.raise j).raise l)
      (sigma_bornMap_comm hne Even.zero x v)

/-- Composites of dotted annuli keep the class modulo the kept relators. -/
theorem keptMk_raisePow {s : Bool} (r : Fin m → ℕ) (k : Multiplicity α)
    (h : 1 ≤ sideCount s k.1 i) (v : CableSpaces A T k.1) :
    keptMk hfac i s x (raisePow (commute_raiseEnd (A := A) (T := T) (x := x)) r (lev k v)) =
      keptMk hfac i s x (lev k v) := by
  induction r using raise_induction generalizing k v with
  | h0 => rw [raisePow_zero, Module.End.one_apply]
  | hstep r j ih =>
    rw [raisePow_add, raisePow_single, Module.End.mul_apply, raiseEnd_lev,
      ih (k.raise j) (one_le_sideCount_addPair j h)]
    exact keptMk_born hfac x h v j

/-- The classes of the marked cables with the negative copies `n`. -/
def levelPiece (A : Theory.{0} F 2) (T : Knot.Tube L) (α : Fin m → ℤ) (i : Fin m)
    (n : Fin m → ℕ) : Submodule F (CableSum A T α) :=
  ⨆ (k : Multiplicity α) (_ : 1 ≤ k.1.1 i ∧ k.1.2 = n), LinearMap.range (lev k)

theorem lev_mem_levelPiece (k : Multiplicity α) (h : 1 ≤ k.1.1 i) (v : CableSpaces A T k.1) :
    lev k v ∈ levelPiece A T α i k.1.2 :=
  Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem ⟨h, rfl⟩ (LinearMap.mem_range_self _ v))

/-- The classes of one level come from one cable. -/
theorem exists_of_mem_levelPiece {n : Fin m → ℕ} {y : CableSum A T α}
    (hy : y ∈ levelPiece A T α i n) : y = 0 ∨
      ∃ (k : Multiplicity α) (_ : 1 ≤ k.1.1 i) (v : CableSpaces A T k.1),
        k.1.2 = n ∧ y = lev k v := by
  by_cases hn : ∃ k : Multiplicity α, 1 ≤ k.1.1 i ∧ k.1.2 = n
  · obtain ⟨k, hk, rfl⟩ := hn
    have hle : levelPiece A T α i k.1.2 ≤ LinearMap.range (lev k) := by
      refine iSup₂_le fun l hl => ?_
      obtain rfl : l = k := Subtype.ext (Prod.ext (funext fun j => by
        have := k.2 j
        have := l.2 j
        have := congrFun hl.2 j
        omega) hl.2)
      exact le_rfl
    obtain ⟨v, rfl⟩ := hle hy
    exact .inr ⟨k, hk, v, rfl, rfl⟩
  · exact .inl ((Submodule.mem_bot F).1
      ((iSup₂_le fun k hk => absurd ⟨k, hk⟩ hn : levelPiece A T α i n ≤ ⊥) hy))

section Turn

variable {δ : ℤ} {θ : ∀ k : Multiplicity α, 1 ≤ k.1.1 i →
  CableSpaces A T k.1 ≃ₗ[F] CableSpaces A T (flipIndex i k.1)}
  (hθ : IsTurn A T α i δ x θ)

/-- A rescaled turn. -/
def turnMap (θ : ∀ k : Multiplicity α, 1 ≤ k.1.1 i →
    CableSpaces A T k.1 ≃ₗ[F] CableSpaces A T (flipIndex i k.1)) (c : (Fin m → ℕ) → F) :
    CableSum A T α →ₗ[F] CableSum A T (turnClass α i) :=
  toLevels fun k => if h : 1 ≤ k.1.1 i then
    c k.1.2 • (lev (flipMult k h) ∘ₗ (θ k h).toLinearMap) else 0

/-- The rescaled inverse of a turn. -/
def unturnMap (θ : ∀ k : Multiplicity α, 1 ≤ k.1.1 i →
    CableSpaces A T k.1 ≃ₗ[F] CableSpaces A T (flipIndex i k.1)) (c : (Fin m → ℕ) → F) :
    CableSum A T (turnClass α i) →ₗ[F] CableSum A T α :=
  toLevels fun l => if h : 1 ≤ l.1.2 i then
    (c (unflipMult l h).1.2)⁻¹ • (lev (unflipMult l h) ∘ₗ
      ((spacesCongr A T (flipIndex_unflipIndex h).symm).trans
        (θ (unflipMult l h) (one_le_unflipMult l h)).symm).toLinearMap) else 0

variable (c : (Fin m → ℕ) → F)

theorem turnMap_lev (k : Multiplicity α) (h : 1 ≤ k.1.1 i) (v : CableSpaces A T k.1) :
    turnMap θ c (lev k v) = c k.1.2 • lev (flipMult k h) (θ k h v) := by
  rw [turnMap, toLevels_lev, dif_pos h]
  rfl

theorem turnMap_lev_of_not (k : Multiplicity α) (h : ¬1 ≤ k.1.1 i) (v : CableSpaces A T k.1) :
    turnMap θ c (lev k v) = 0 := by
  rw [turnMap, toLevels_lev, dif_neg h, LinearMap.zero_apply]

theorem unturnMap_lev (k : Multiplicity α) (h : 1 ≤ k.1.1 i)
    (w : CableSpaces A T (flipIndex i k.1)) :
    unturnMap θ c (lev (flipMult k h) w) = (c k.1.2)⁻¹ • lev k ((θ k h).symm w) := by
  rw [unturnMap, toLevels_lev, dif_pos (one_le_flipMult k h)]
  have aux : ∀ (k' : Multiplicity α) (h' : 1 ≤ k'.1.1 i) (e : k' = k)
      (e' : flipIndex i k.1 = flipIndex i k'.1),
      (c k'.1.2)⁻¹ • lev k' ((θ k' h').symm (spacesCongr A T e' w)) =
        (c k.1.2)⁻¹ • lev k ((θ k h).symm w) := by
    intro k' h' e e'
    subst e
    rfl
  exact aux _ _ (Subtype.ext (unflipIndex_flipIndex h)) _

/-- Every cable with the turned copy comes from turning. -/
theorem exists_flipMult (l : Multiplicity (turnClass α i)) (h : 1 ≤ l.1.2 i) :
    ∃ (k : Multiplicity α) (hk : 1 ≤ k.1.1 i), flipMult k hk = l :=
  ⟨_, one_le_unflipMult l h, Subtype.ext (flipIndex_unflipIndex h)⟩

include hθ in
/-- A bare annulus through a turn. -/
theorem exists_lev_turn_bare (k : Multiplicity α) (h : 1 ≤ k.1.1 i) (j : Fin m) :
    ∃ κ : F, κ ≠ 0 ∧ ∀ v,
      lev (flipMult (k.raise j) (le_addPair_fst h))
          (θ (k.raise j) (le_addPair_fst h) (A.bareMap T k.1 j v)) =
        κ • lev ((flipMult k h).raise j) (A.bareMap T (flipIndex i k.1) j (θ k h v)) := by
  obtain ⟨κ, hκ, e⟩ := hθ.bare k h j
  refine ⟨κ, hκ, fun v => ?_⟩
  rw [← map_smul]
  exact lev_congr (k := flipMult (k.raise j) (le_addPair_fst h)) (l := (flipMult k h).raise j)
    (e v)

include hθ in
/-- A dotted annulus through a turn. -/
theorem exists_lev_turn_born (k : Multiplicity α) (h : 1 ≤ k.1.1 i) (j : Fin m) :
    ∃ κ : F, κ ≠ 0 ∧ ∀ v,
      lev (flipMult (k.raise j) (le_addPair_fst h))
          (θ (k.raise j) (le_addPair_fst h) (A.bornMap T k.1 j x v)) =
        κ • lev ((flipMult k h).raise j) (A.bornMap T (flipIndex i k.1) j x (θ k h v)) := by
  obtain ⟨κ₁, hκ₁, e₁⟩ := hθ.dot (k.raise j) (le_addPair_fst h) (Strand.newPos k.1 j)
  obtain ⟨κ₂, hκ₂, e₂⟩ := hθ.bare k h j
  refine ⟨κ₁ * κ₂, mul_ne_zero hκ₁ hκ₂, fun v => ?_⟩
  have hcode : (Strand.flip (le_addPair_fst (j := j) h) (Strand.newPos k.1 j)).code =
      (Strand.newPos (flipIndex i k.1) j).code :=
    congrArg (fun q : Σ l : (Fin m → ℕ) × (Fin m → ℕ), Strand l => q.2.code)
      (Strand.flip_born h j true)
  have e₂' : (⟨flipIndex i (addPair k.1 j), θ (k.raise j) (le_addPair_fst h)
      (A.bareMap T k.1 j v)⟩ :
        Σ l : (Fin m → ℕ) × (Fin m → ℕ), CableSpaces A T l) =
      ⟨addPair (flipIndex i k.1) j,
        κ₂ • A.bareMap T (flipIndex i k.1) j (θ k h v)⟩ := e₂ v
  have e₃ := lev_congr (k := flipMult (k.raise j) (le_addPair_fst h))
    (l := (flipMult k h).raise j) (sigma_strandDot_congr x hcode e₂')
  simp only [map_smul] at e₃
  simp only [Theory.bornMap, LinearMap.comp_apply]
  rw [e₁, map_smul, e₃, smul_smul]

include hθ in
/-- An exchange through a turn. -/
theorem exists_turn_swap (k : Multiplicity α) (h : 1 ≤ k.1.1 i) {a b : Strand k.1}
    (ha : a ≠ Strand.first h) (hb : b ≠ Strand.first h) {σ : CablePerm k.1}
    (hσ : σ.onStrands = Equiv.swap a b) {σ' : CablePerm (flipIndex i k.1)}
    (hσ' : σ'.onStrands = Equiv.swap (Strand.flip h a) (Strand.flip h b)) :
    ∃ κ : F, κ ≠ 0 ∧ ∀ v, θ k h (A.permMap (hfac _) σ v) =
      κ • A.permMap (hfac _) σ' (θ k h v) := by
  obtain ⟨β, E, hβ, hE, -⟩ := A.exists_braid_strandDot (T := T) σ
  obtain ⟨β', E', hβ', hE', -⟩ := A.exists_braid_strandDot (T := T) σ'
  obtain ⟨κ, hκ, e⟩ := hθ.braid k h β β' E E' hE hE'
    (by rw [hβ, hσ]; exact Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm)
    (fun q => by rw [hβ, hβ', hσ, hσ', (Strand.flip h).injective.swap_apply])
  refine ⟨κ, hκ, fun v => ?_⟩
  have := e v
  rwa [Theory.totalMap_eq_permMap hfac hE, hβ, Theory.totalMap_eq_permMap hfac hE', hβ'] at this

theorem marked_eq_first (k : Multiplicity α) (h : 1 ≤ k.1.1 i) :
    Strand.marked (k := k.1) (i := i) true h = Strand.first h := rfl

theorem flip_marked (k : Multiplicity α) (h : 1 ≤ k.1.1 i) :
    Strand.flip h (Strand.marked (k := k.1) (i := i) true h) =
      Strand.marked false (one_le_flipMult k h) := by
  rw [marked_eq_first, Strand.flip_first]
  exact Strand.code_injective (Strand.code_marked false _).symm

theorem direction_flip (k : Multiplicity α) (h : 1 ≤ k.1.1 i) (a : Strand k.1)
    (ha : a ≠ Strand.first h) :
    (Strand.flip h a).1 = a.1 ∧ (Strand.flip h a).direction = a.direction := by
  have key : ∀ {l : (Fin m → ℕ) × (Fin m → ℕ)} (b : Strand l),
      b.code.1 = b.1 ∧ b.direction = bif b.code.2.1 then 1 else -1 := fun b => by
    obtain ⟨_, y | y⟩ := b <;> exact ⟨rfl, rfl⟩
  obtain ⟨hfst, hdir⟩ := key (Strand.flip h a)
  rw [← hfst, hdir, ← (key a).1, (key a).2, Strand.code_flip]
  have hne : a.code ≠ (i, true, 0) := fun e => ha (Strand.code_injective e)
  revert hne
  generalize a.code = q
  intro hne
  obtain ⟨j, t, y⟩ := q
  by_cases hj : j = i
  · subst hj
    cases t
    · simp [Strand.flipCode]
    · have hy : y ≠ 0 := fun e => hne (by rw [e])
      simp [Strand.flipCode, hy]
  · simp [Strand.flipCode, hj]

include hθ in
/-- The shift of a turn, read backwards. -/
theorem exists_symm_of (k : Multiplicity α) (h : 1 ≤ k.1.1 i) (d : ℤ × ℤ)
    (w : A.space (cable T (flipIndex i k.1)) d) :
    ∃ v, (θ k h).symm (DirectSum.of (fun d => A.space (cable T (flipIndex i k.1)) d) d w) =
      DirectSum.of (fun d => A.space (cable T k.1) d) (d - (δ, -δ)) v := by
  set u := (θ k h).symm (DirectSum.of (fun d => A.space (cable T (flipIndex i k.1)) d) d w)
  refine ⟨u (d - (δ, -δ)), (θ k h).injective (DFinsupp.ext fun e => ?_)⟩
  have key : ∀ y : CableSpaces A T k.1, (θ k h y) d =
      (θ k h (DirectSum.of (fun d => A.space (cable T k.1) d) (d - (δ, -δ))
        (y (d - (δ, -δ))))) d := by
    intro y
    induction y using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, DirectSum.add_apply, ha, hb]
    | of q v =>
      rcases eq_or_ne q (d - (δ, -δ)) with rfl | hq
      · rw [DirectSum.of_eq_same]
      · obtain ⟨z, hz⟩ := hθ.degree k h q v
        rw [DirectSum.of_eq_of_ne _ _ _ hq.symm, map_zero, map_zero, hz,
          DirectSum.of_eq_of_ne _ _ _ fun e => hq (by rw [e, add_sub_cancel_right])]
        rfl
  obtain ⟨z, hz⟩ := hθ.degree k h (d - (δ, -δ)) (u (d - (δ, -δ)))
  have hu : θ k h u = DirectSum.of (fun d => A.space (cable T (flipIndex i k.1)) d) d w :=
    (θ k h).apply_symm_apply _
  rcases eq_or_ne e d with rfl | he
  · exact key u
  · rw [hu, hz, DirectSum.of_eq_of_ne _ _ _ he,
      DirectSum.of_eq_of_ne _ _ _ (by rwa [sub_add_cancel])]

variable [CharZero F] (hA : A.IsKhRTwo) (hsad : HasSaddleRelation A T x)

include hfac hθ hA hsad in
/-- **Periodicity across one turn.** -/
theorem nonempty_gradedPiece_equiv_of_isTurn (hx : A.IsDot x) (p : ℤ × ℤ) :
    Nonempty (↥(CabledHomology.gradedPiece A T α p) ≃ₗ[F]
      ↥(CabledHomology.gradedPiece A T (turnClass α i) (p + (δ, -δ)))) := by
  classical
  -- the potential
  let f := turnMap θ (fun _ => (1 : F))
  have hf1 : ∀ k h v, f (lev k v) = lev (flipMult k h) (θ k h v) := fun k h v => by
    rw [turnMap_lev _ k h, one_smul]
  have hV : ∀ n j, ∀ y ∈ levelPiece A T α i n,
      raiseEnd j x y ∈ levelPiece A T α i (n + Pi.single j 1) := by
    intro n j y hy
    rcases exists_of_mem_levelPiece hy with rfl | ⟨k, hk, v, rfl, rfl⟩
    · simp
    · rw [raiseEnd_lev]
      exact lev_mem_levelPiece (k.raise j) (le_addPair_fst hk) _
  have hinj : ∀ n, ∀ y ∈ levelPiece A T α i n, f y = 0 → y = 0 := by
    intro n y hy h0
    rcases exists_of_mem_levelPiece hy with rfl | ⟨k, hk, v, rfl, rfl⟩
    · rfl
    · rw [hf1 k hk, LinearMap.map_eq_zero_iff _ (lev_injective _),
        LinearEquiv.map_eq_zero_iff] at h0
      rw [h0, map_zero]
  have hf : ∀ n j, ∃ κ : F, κ ≠ 0 ∧ ∀ y ∈ levelPiece A T α i n,
      f (raiseEnd j x y) = κ • raiseEnd j x (f y) := by
    intro n j
    by_cases hn : ∃ k : Multiplicity α, 1 ≤ k.1.1 i ∧ k.1.2 = n
    swap
    · refine ⟨1, one_ne_zero, fun y hy => ?_⟩
      rcases exists_of_mem_levelPiece hy with rfl | ⟨k, hk, v, hkn, rfl⟩
      · simp
      · exact absurd ⟨k, hk, hkn⟩ hn
    obtain ⟨k, hk, rfl⟩ := hn
    obtain ⟨κ, hκ, e⟩ := exists_lev_turn_born hθ k hk j
    refine ⟨κ, hκ, fun y hy => ?_⟩
    rcases exists_of_mem_levelPiece hy with rfl | ⟨l, hl, v, hln, rfl⟩
    · simp
    obtain rfl : l = k := Subtype.ext (Prod.ext (funext fun a => by
      have := k.2 a
      have := l.2 a
      have := congrFun hln a
      omega) hln)
    rw [raiseEnd_lev, hf1 _ hk, raiseEnd_lev, hf1 (l.raise j) (le_addPair_fst hk)]
    exact e v
  have hB : ∀ {β : Fin m → ℤ} (j l : Fin m),
      Commute (raiseEnd (A := A) (T := T) (α := β) j x) (raiseEnd l x) :=
    fun {β} j l => commute_raiseEnd j l
  obtain ⟨c, hc0, hc⟩ := exists_potential hB _ hB hV f hinj hf
  -- where composites vanish both sides see nothing
  have hdead : ∀ (k : Multiplicity α) (h : 1 ≤ k.1.1 i),
      ¬Survives _ hB (levelPiece A T α i) k.1.2 → ∀ v,
      keptMk hfac i true x (lev k v) = 0 ∧
        keptMk hfac i false x (lev (flipMult k h) (θ k h v)) = 0 := by
    intro k h hk v
    obtain ⟨r, hr⟩ := not_forall.1 hk
    have hr' : ∀ y ∈ levelPiece A T α i k.1.2, raisePow hB r y = 0 := fun y hy =>
      not_not.1 fun hne => hr ⟨y, hy, hne⟩
    have h0 := hr' _ (lev_mem_levelPiece k h v)
    obtain ⟨u, hu, hu'⟩ := exists_scalar hB _ hB hV f hf k.1.2 r
    have h1 := hu' _ (lev_mem_levelPiece k h v)
    rw [h0, map_zero, hf1 k h, eq_comm, smul_eq_zero, or_iff_right hu] at h1
    constructor
    · rw [← keptMk_raisePow hfac r k (s := true) h v, h0, map_zero]
    · rw [← keptMk_raisePow hfac r (flipMult k h) (s := false) (one_le_flipMult k h), h1, map_zero]
  -- where they do not, the rescaled turn commutes
  have hlive : ∀ (k : Multiplicity α) (h : 1 ≤ k.1.1 i),
      Survives _ hB (levelPiece A T α i) k.1.2 → ∀ j v,
      c (k.raise j).1.2 • lev (flipMult (k.raise j) (le_addPair_fst h))
          (θ (k.raise j) (le_addPair_fst h) (A.bornMap T k.1 j x v)) =
        c k.1.2 • lev ((flipMult k h).raise j) (A.bornMap T (flipIndex i k.1) j x (θ k h v)) := by
    intro k h hk j v
    have e := hc _ hk j _ (lev_mem_levelPiece k h v)
    rw [raiseEnd_lev, hf1 k h, hf1 (k.raise j) (le_addPair_fst h), raiseEnd_lev] at e
    exact e
  let g := turnMap θ c
  let g' := unturnMap θ c
  have hgg : ∀ k h v, g' (g (lev k v)) = lev (A := A) (T := T) k v := fun k h v => by
    rw [turnMap_lev c k h, map_smul, unturnMap_lev c k h, LinearEquiv.symm_apply_apply, smul_smul,
      mul_inv_cancel₀ (hc0 _), one_smul]
  have hgg' : ∀ k h w, g (g' (lev (flipMult k h) w)) = lev (flipMult k h) w := fun k h w => by
    rw [unturnMap_lev c k h, map_smul, turnMap_lev c k h, LinearEquiv.apply_symm_apply, smul_smul,
      inv_mul_cancel₀ (hc0 _), one_smul]
  have hdot : ∀ (k : Multiplicity α) h, ∃ κ : F, κ ≠ 0 ∧ ∀ v,
      g (dotEnd i true x (lev k v)) = dotEnd i false x (κ • lev (flipMult k h) (θ k h v)) := by
    intro k h
    obtain ⟨κ, hκ, e⟩ := hθ.dot k h (Strand.marked (k := k.1) (i := i) true h)
    refine ⟨c k.1.2 * κ, mul_ne_zero (hc0 _) hκ, fun v => ?_⟩
    rw [dotEnd_lev (k := k) (i := i) (s := true) x h, turnMap_lev c k h, e, flip_marked, map_smul,
      map_smul, smul_smul, dotEnd_lev (k := flipMult k h) (i := i) (s := false) x
        (one_le_flipMult k h)]
  have hg : IsTransfer hfac x i i true false (δ, -δ) g := by
    refine ⟨keptRelators_le_ker_of_scalars hfac x hsad _ (fun k h j v => ?_) (fun k h j v => ?_)
      fun k h a b hab hdir ha hb σ hσ => ?_, fun y => ?_, fun q => ?_⟩
    · simp only [LinearMap.comp_apply]
      rw [turnMap_lev c k h, turnMap_lev c (k.raise j) (le_addPair_fst h)]
      by_cases hk : Survives _ hB (levelPiece A T α i) k.1.2
      · rw [hlive k h hk, map_smul, map_smul,
          keptMk_born hfac x (i := i) (s := false) (k := flipMult k h) (one_le_flipMult k h)]
      · obtain ⟨κ, -, e⟩ := exists_lev_turn_born hθ k h j
        rw [e, map_smul, map_smul, map_smul,
          keptMk_born hfac x (i := i) (s := false) (k := flipMult k h) (one_le_flipMult k h),
          (hdead k h hk v).2]
        simp only [smul_zero]
    · obtain ⟨κ, -, e⟩ := exists_lev_turn_bare hθ k h j
      simp only [LinearMap.comp_apply]
      rw [turnMap_lev c (k.raise j) (le_addPair_fst h), e, map_smul, map_smul,
        keptMk_bare hfac x (i := i) (s := false) (k := flipMult k h) (one_le_flipMult k h),
        smul_zero, smul_zero]
    · obtain ⟨ha₁, ha₂⟩ := direction_flip k h a ha
      obtain ⟨hb₁, hb₂⟩ := direction_flip k h b hb
      obtain ⟨σ', -, hσ'⟩ := exists_onStrands_eq_swap (a := Strand.flip h a)
        (b := Strand.flip h b) (by rw [ha₁, hb₁, hab]) (Strand.isLeft_eq (by rw [ha₂, hb₂, hdir]))
      obtain ⟨κ, -, e⟩ := exists_turn_swap hfac hθ k h ha hb hσ hσ'
      refine ⟨κ, fun v => ?_⟩
      have hfix : σ'.onStrands (Strand.marked false (one_le_flipMult k h)) =
          Strand.marked false (one_le_flipMult k h) := by
        rw [hσ', ← flip_marked k h]
        exact Equiv.swap_apply_of_ne_of_ne (fun e => ha ((Strand.flip h).injective e).symm)
          fun e => hb ((Strand.flip h).injective e).symm
      simp only [LinearMap.comp_apply]
      rw [turnMap_lev c k h, turnMap_lev c k h, e, map_smul, map_smul, map_smul, map_smul,
        keptMk_perm hfac x (i := i) (s := false) (k := flipMult k h) (one_le_flipMult k h) _ σ'
          hfix,
        smul_comm]
    · induction y using cableSum_induction with
      | h0 => simp
      | hadd a b ha hb => simp only [map_add]; exact add_mem ha hb
      | hlev k v =>
        by_cases h : 1 ≤ k.1.1 i
        · obtain ⟨κ, -, e⟩ := hdot k h
          rw [e]
          exact LinearMap.mem_range_self _ _
        · rw [(lev_eq_zero_of_not hfac x v (i := i) (s := true) h).2.2, map_zero]
          exact zero_mem _
    · rw [sumPiece, Submodule.map_span]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨k, d, v, rfl, rfl⟩, rfl⟩
      by_cases h : 1 ≤ k.1.1 i
      · obtain ⟨w, hw⟩ := hθ.degree k h d v
        rw [turnMap_lev c k h, hw]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨flipMult k h, _, w, ?_, rfl⟩)
        simp only [cableDegree, add_right_comm d]
        congr 3
        refine Finset.sum_congr rfl fun a _ => ?_
        rcases eq_or_ne a i with rfl | ha <;> simp [flipIndex, *]
      · rw [turnMap_lev_of_not c k h]
        exact zero_mem _
  have hg' : IsTransfer hfac x i i false true (-(δ, -δ)) g' := by
    refine ⟨keptRelators_le_ker_of_scalars hfac x hsad _ (fun l hl j w => ?_) (fun l hl j w => ?_)
      fun l hl a' b' hab hdir ha hb σ' hσ' => ?_, fun y => ?_, fun q => ?_⟩
    · obtain ⟨k, h, rfl⟩ := exists_flipMult l hl
      obtain ⟨v, rfl⟩ := (θ k h).surjective w
      obtain ⟨κ, hκ, e⟩ := exists_lev_turn_born hθ k h j
      simp only [LinearMap.comp_apply]
      rw [unturnMap_lev c k h, LinearEquiv.symm_apply_apply, map_smul]
      have hr : lev ((flipMult k h).raise j) (A.bornMap T (flipIndex i k.1) j x (θ k h v)) =
          κ⁻¹ • lev (flipMult (k.raise j) (le_addPair_fst h))
            (θ (k.raise j) (le_addPair_fst h) (A.bornMap T k.1 j x v)) := by
        rw [e, smul_smul, inv_mul_cancel₀ hκ, one_smul]
      change keptMk hfac i true x (g' (lev ((flipMult k h).raise j)
        (A.bornMap T (flipIndex i k.1) j x (θ k h v)))) = _
      by_cases hk : Survives _ hB (levelPiece A T α i) k.1.2
      · have e2 := congrArg g' (hlive k h hk j v)
        rw [map_smul, unturnMap_lev c (k.raise j), LinearEquiv.symm_apply_apply, smul_smul,
          mul_inv_cancel₀ (hc0 _), one_smul, map_smul] at e2
        rw [show g' (lev ((flipMult k h).raise j) (A.bornMap T (flipIndex i k.1) j x (θ k h v))) =
            (c k.1.2)⁻¹ • lev (k.raise j) (A.bornMap T k.1 j x v) by
          rw [e2, smul_smul, inv_mul_cancel₀ (hc0 _), one_smul], map_smul,
          keptMk_born hfac x (k := k) (s := true) h]
      · rw [hr, map_smul, unturnMap_lev c (k.raise j), LinearEquiv.symm_apply_apply, map_smul,
          map_smul, keptMk_born hfac x (k := k) (s := true) h, (hdead k h hk v).1, smul_zero,
          smul_zero, smul_zero]
    · obtain ⟨k, h, rfl⟩ := exists_flipMult l hl
      obtain ⟨v, rfl⟩ := (θ k h).surjective w
      obtain ⟨κ, hκ, e⟩ := exists_lev_turn_bare hθ k h j
      simp only [LinearMap.comp_apply]
      have hr : lev ((flipMult k h).raise j) (A.bareMap T (flipIndex i k.1) j (θ k h v)) =
          κ⁻¹ • lev (flipMult (k.raise j) (le_addPair_fst h))
            (θ (k.raise j) (le_addPair_fst h) (A.bareMap T k.1 j v)) := by
        rw [e, smul_smul, inv_mul_cancel₀ hκ, one_smul]
      change keptMk hfac i true x (g' (lev ((flipMult k h).raise j)
        (A.bareMap T (flipIndex i k.1) j (θ k h v)))) = 0
      rw [hr, map_smul, unturnMap_lev c (k.raise j), LinearEquiv.symm_apply_apply, map_smul,
        map_smul, keptMk_bare hfac x (k := k) (s := true) h, smul_zero, smul_zero]
    · obtain ⟨k, h, rfl⟩ := exists_flipMult l hl
      obtain ⟨a, rfl⟩ := (Strand.flip h).surjective a'
      obtain ⟨b, rfl⟩ := (Strand.flip h).surjective b'
      have ha' : a ≠ Strand.first h := fun e => ha (by rw [e, ← marked_eq_first, flip_marked])
      have hb' : b ≠ Strand.first h := fun e => hb (by rw [e, ← marked_eq_first, flip_marked])
      obtain ⟨ha₁, ha₂⟩ := direction_flip k h a ha'
      obtain ⟨hb₁, hb₂⟩ := direction_flip k h b hb'
      obtain ⟨σ, -, hσ⟩ := exists_onStrands_eq_swap (a := a) (b := b)
        (by rw [← ha₁, hab, hb₁]) (Strand.isLeft_eq (by rw [← ha₂, hdir, hb₂]))
      obtain ⟨κ, hκ, e⟩ := exists_turn_swap hfac hθ k h ha' hb' hσ hσ'
      refine ⟨κ⁻¹, fun w => ?_⟩
      obtain ⟨v, rfl⟩ := (θ k h).surjective w
      have hfix : σ.onStrands (Strand.marked true h) = Strand.marked true h := by
        rw [hσ]
        exact Equiv.swap_apply_of_ne_of_ne ha'.symm hb'.symm
      have hr : A.permMap (hfac (flipMult k h).1) σ' (θ k h v) =
          κ⁻¹ • θ k h (A.permMap (hfac k.1) σ v) := by
        rw [e, smul_smul, inv_mul_cancel₀ hκ, one_smul]
      simp only [LinearMap.comp_apply]
      rw [hr]
      simp only [map_smul]
      rw [unturnMap_lev c k h, unturnMap_lev c k h, LinearEquiv.symm_apply_apply,
        LinearEquiv.symm_apply_apply, map_smul, map_smul,
        keptMk_perm hfac x (k := k) (s := true) h _ σ hfix]
    · induction y using cableSum_induction with
      | h0 => simp
      | hadd a b ha hb => simp only [map_add]; exact add_mem ha hb
      | hlev l w =>
        by_cases hl : 1 ≤ sideCount false l.1 i
        swap
        · rw [(lev_eq_zero_of_not hfac x w (i := i) (s := false) hl).2.2, map_zero]
          exact zero_mem _
        obtain ⟨k, h, rfl⟩ := exists_flipMult l hl
        obtain ⟨v, rfl⟩ := (θ k h).surjective w
        obtain ⟨κ, hκ, e⟩ := hdot k h
        rw [show dotEnd i false x (lev (flipMult k h) (θ k h v)) =
            κ⁻¹ • g (dotEnd i true x (lev k v)) by
          rw [e, map_smul, smul_smul, inv_mul_cancel₀ hκ, one_smul], map_smul,
          dotEnd_lev (k := k) (i := i) (s := true) x h, hgg k h,
          ← dotEnd_lev (k := k) (i := i) (s := true) x h]
        exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)
    · rw [sumPiece, Submodule.map_span]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨l, d, w, rfl, rfl⟩, rfl⟩
      by_cases hl : 1 ≤ l.1.2 i
      · obtain ⟨k, h, rfl⟩ := exists_flipMult l hl
        obtain ⟨v, hv⟩ := exists_symm_of hθ k h d w
        change unturnMap θ c (lev (flipMult k h)
          (DirectSum.of (fun d => A.space (cable T (flipIndex i k.1)) d) d w)) ∈ _
        rw [unturnMap_lev c k h, hv]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, _, v, ?_, rfl⟩)
        simp only [cableDegree, sub_eq_add_neg, add_right_comm d]
        congr 3
        refine Finset.sum_congr rfl fun a _ => ?_
        rcases eq_or_ne a i with rfl | ha <;> simp [flipIndex, *]
      · simp only [g', unturnMap, toLevels_lev, dif_neg hl, LinearMap.zero_apply]
        exact zero_mem _
  refine nonempty_gradedPiece_equiv_of_transfer hfac x hA hsad hx hg hg' (fun y => ?_)
    (fun y => ?_) p
  · induction y using cableSum_induction with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hlev k v =>
      by_cases h : 1 ≤ k.1.1 i
      · rw [dotEnd_lev (k := k) (i := i) (s := true) x h, hgg k h]
      · rw [(lev_eq_zero_of_not hfac x v (i := i) (s := true) h).2.2, map_zero, map_zero]
  · induction y using cableSum_induction with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hlev l w =>
      by_cases hl : 1 ≤ sideCount false l.1 i
      · obtain ⟨k, h, rfl⟩ := exists_flipMult l hl
        rw [dotEnd_lev (k := flipMult k h) (i := i) (s := false) x hl]
        exact hgg' k h _
      · rw [(lev_eq_zero_of_not hfac x w (i := i) (s := false) hl).2.2, map_zero, map_zero]

end Turn

end Lasagna

end
