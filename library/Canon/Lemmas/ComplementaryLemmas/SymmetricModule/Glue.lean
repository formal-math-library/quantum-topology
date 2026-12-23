import Canon.Lemmas.ComplementaryLemmas.SymmetricModule.Product

/-!
# Gluing two nullhomotopies

Two nullhomotopies of a based map `Sᵈ → X` glue to a based map `S^{1+d} → X` on the union of the
two cones. For based maps `f`, `g` and `h` a nullhomotopy of `f·g` and one of `g·h` give two
nullhomotopies of `f·g·h`.

## Main definitions and results

* `ComplementaryLemmas.SymmetricModule.glueNullhomotopies`: the glued map.
* `ComplementaryLemmas.SymmetricModule.loopProduct_assoc`: the geometric product is associative.
* `ComplementaryLemmas.SymmetricModule.bracketLoop`: the map `(H·Sᶜ) ∪ (Sᵃ·H̄)`.
* `ComplementaryLemmas.SymmetricModule.bracketLoop_homotopic`: if `f` itself is nullhomotopic, then this
  map is the product of a glued map and `h`.
-/

open CategoryTheory OnePoint Topology SymmetricRingSpectrum SymmetricSpectrum
open scoped unitInterval

noncomputable section

universe u

namespace ComplementaryLemmas.SymmetricModule

section Glue

variable {X : Type u} [TopologicalSpace X] {x : X} {d : ℕ}

/-- **The based map `S^{1+d} → X` that two nullhomotopies of a based map `Sᵈ → X` give**, on the
union of the two cones. The first coordinate of the cube runs through the first cone, from its tip
to the sphere, and then through the second cone. -/
def glueNullhomotopies {u : GenLoop (Fin d) X x} (H H' : Nullhomotopy u) :
    GenLoop (Fin (d + 1)) X x :=
  ⟨⟨fun t => H.symm.trans H' (t 0, Fin.tail t), (H.symm.trans H').continuous.comp
    ((continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ))⟩,
    fun t ⟨i, hi⟩ => by
      change H.symm.trans H' (t 0, Fin.tail t) = x
      induction i using Fin.cases with
      | zero =>
        rcases hi with h | h
        · rw [h]
          exact (H.symm.trans H').apply_zero _
        · rw [h]
          exact (H.symm.trans H').apply_one _
      | succ i => exact (H.symm.trans H').eq_fst _ ⟨i, hi⟩⟩

/-- The values of the glued map. -/
theorem glueNullhomotopies_apply {u : GenLoop (Fin d) X x} (H H' : Nullhomotopy u)
    (t : Fin (d + 1) → I) : glueNullhomotopies H H' t =
      if h : (t 0 : ℝ) ≤ 1 / 2 then
        H (σ ⟨2 * t 0, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨(t 0).2.1, h⟩⟩, Fin.tail t)
      else
        H' (⟨2 * t 0 - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, (t 0).2.2⟩⟩,
          Fin.tail t) :=
  ContinuousMap.HomotopyRel.trans_apply _ _ _

/-- **A square of homotopies.** Let `S` be a family of based maps `Sᵈ → X` with two parameters that
is constant when one of the parameters is `1`. Then a nullhomotopy of the map at `(0, 0)` glues to
homotopic maps with the families on the two other sides of the square. -/
theorem glue_homotopic_of_square {u : GenLoop (Fin d) X x} (H A B : Nullhomotopy u)
    (S : C((I × I) × (Fin d → I), X)) (hA : ∀ s t, S ((0, s), t) = A (s, t))
    (hB : ∀ s t, S ((s, 0), t) = B (s, t)) (h₁ : ∀ s t, S ((1, s), t) = x)
    (h₂ : ∀ s t, S ((s, 1), t) = x)
    (h₀ : ∀ s t, t ∈ Cube.boundary (Fin d) → S (s, t) = x) :
    GenLoop.Homotopic (glueNullhomotopies H A) (glueNullhomotopies H B) := by
  -- the two parameters at the end of the path at time `r`
  let p : C(I, I) := ⟨fun r => Set.projIcc 0 1 zero_le_one (2 * (r : ℝ)), by fun_prop⟩
  let q : C(I, I) := ⟨fun r => Set.projIcc 0 1 zero_le_one (2 - 2 * (r : ℝ)), by fun_prop⟩
  have hp₀ : p 0 = 0 := Subtype.ext (by simp [p])
  have hp₁ : p 1 = 1 := Subtype.ext (by simp [p, Set.projIcc])
  have hq₀ : q 0 = 1 := Subtype.ext (by simp [q, Set.projIcc])
  have hq₁ : q 1 = 0 := Subtype.ext (by simp [q])
  have hpq (r : I) : p r = 1 ∨ q r = 1 := by
    rcases le_total (r : ℝ) (1 / 2) with h | h
    · exact .inr (Set.projIcc_of_right_le zero_le_one (by linarith))
    · exact .inl (Set.projIcc_of_right_le zero_le_one (by linarith))
  let v : C(I × (Fin d → I), X) := u.1.comp ContinuousMap.snd
  let F₁ : ContinuousMap.Homotopy (ContinuousMap.const _ x) v :=
    { toFun := fun s => H (σ s.1, s.2.2)
      continuous_toFun := H.continuous.comp (by fun_prop)
      map_zero_left := fun s => (congrArg (fun r => H (r, s.2)) unitInterval.symm_zero).trans
        (H.apply_one _)
      map_one_left := fun s => (congrArg (fun r => H (r, s.2)) unitInterval.symm_one).trans
        (H.apply_zero _) }
  let F₂ : ContinuousMap.Homotopy v (ContinuousMap.const _ x) :=
    { toFun := fun s => S ((s.1 * p s.2.1, s.1 * q s.2.1), s.2.2)
      continuous_toFun := S.continuous.comp (by fun_prop)
      map_zero_left := fun s => by
        rw [zero_mul, zero_mul]
        exact (hA 0 s.2).trans (A.apply_zero _)
      map_one_left := fun s => by
        rw [one_mul, one_mul]
        rcases hpq s.1 with h | h
        · rw [h]
          exact h₁ _ _
        · rw [h]
          exact h₂ _ _ }
  have hF (r : I) (t : Fin (d + 1) → I) (ht : t ∈ Cube.boundary (Fin (d + 1))) :
      F₁.trans F₂ (t 0, r, Fin.tail t) = x := by
    obtain ⟨i, hi⟩ := ht
    induction i using Fin.cases with
    | zero =>
      rcases hi with h | h
      · rw [h]
        exact (F₁.trans F₂).apply_zero _
      · rw [h]
        exact (F₁.trans F₂).apply_one _
    | succ i =>
      have ht' : Fin.tail t ∈ Cube.boundary (Fin d) := ⟨i, hi⟩
      rw [ContinuousMap.Homotopy.trans_apply]
      split_ifs
      · exact (H.eq_fst _ ht').trans (u.2 _ ht')
      · exact h₀ _ _ ht'
  refine ⟨{
    toFun := fun s => F₁.trans F₂ (s.2 0, s.1, Fin.tail s.2)
    continuous_toFun := (F₁.trans F₂).continuous.comp (((continuous_apply 0).comp
      continuous_snd).prodMk (continuous_fst.prodMk ((continuous_pi fun i : Fin d =>
        continuous_apply i.succ).comp continuous_snd)))
    map_zero_left := fun t => ?_
    map_one_left := fun t => ?_
    prop' := fun r t ht => (hF r t ht).trans ((glueNullhomotopies H A).2 t ht).symm }⟩
  · refine (ContinuousMap.Homotopy.trans_apply _ _ _).trans
      (Eq.trans ?_ (glueNullhomotopies_apply H A t).symm)
    split_ifs
    · rfl
    · change S ((_ * p 0, _ * q 0), _) = _
      rw [hp₀, hq₀, mul_zero, mul_one, hA]
  · refine (ContinuousMap.Homotopy.trans_apply _ _ _).trans
      (Eq.trans ?_ (glueNullhomotopies_apply H B t).symm)
    split_ifs
    · rfl
    · change S ((_ * p 1, _ * q 1), _) = _
      rw [hp₁, hq₁, mul_zero, mul_one, hB]

end Glue

section Bracket

variable {R : SymmetricRingSpectrum.{u}} {M : R.RightModule} {a b c n m p : ℕ}
  {f : GenLoop (Fin a) (M.M n) (M.base n)} {g : GenLoop (Fin b) (R.R m) (R.base m)}

/-- **The geometric product is associative.** -/
theorem loopProduct_assoc (f : GenLoop (Fin a) (M.M n) (M.base n))
    (g : GenLoop (Fin b) (R.R m) (R.base m)) (h : GenLoop (Fin c) (R.R p) (R.base p)) :
    loopProduct M (Nat.add_assoc a b c).symm (Nat.add_assoc n m p).symm f
      (loopProduct R.toRightModule rfl rfl g h) =
        loopProduct M rfl rfl (loopProduct M rfl rfl f g) h :=
  GenLoop.ext _ _ fun t => by
    refine Eq.trans ?_ (M.α_assoc n m p _ _ _).symm
    refine congrArg₂ (M.α n (m + p) _ _) rfl (congrArg₂ (R.μ m p _ rfl) ?_ ?_)
    · exact congrArg g (funext fun i => congrArg t (Fin.ext rfl))
    · exact congrArg h (funext fun i => congrArg t (Fin.ext (Nat.add_assoc a b i).symm))

/-- **The based map** `(H·Sᶜ) ∪ (Sᵃ·H̄) : S^{1+a+b+c} → M_{n+m+p}` that a nullhomotopy `H` of `f·g`
and a nullhomotopy `H̄` of `g·h` give. -/
def bracketLoop (H : Nullhomotopy (loopProduct M rfl rfl f g))
    {h : GenLoop (Fin c) (R.R p) (R.base p)}
    (H' : Nullhomotopy (loopProduct R.toRightModule rfl rfl g h)) :
    GenLoop (Fin (a + b + c + 1)) (M.M (n + m + p)) (M.base (n + m + p)) :=
  glueNullhomotopies (H.mulRight rfl rfl h)
    ((H'.mulLeft (Nat.add_assoc a b c).symm (Nat.add_assoc n m p).symm f).cast
      (congrArg Subtype.val (loopProduct_assoc f g h)) rfl)

/-- The product of a glued map and a based map is the map that the products of the nullhomotopies
give. -/
theorem glueNullhomotopies_mulRight {u : GenLoop (Fin a) (M.M n) (M.base n)}
    (H B : Nullhomotopy u) (hd : a + 1 + c = a + c + 1) (h : GenLoop (Fin c) (R.R p) (R.base p)) :
    glueNullhomotopies (H.mulRight rfl rfl h) (B.mulRight rfl rfl h) =
      loopProduct M hd rfl (glueNullhomotopies H B) h :=
  GenLoop.ext _ _ fun t => by
    have key (s : I) (y : Fin (a + c) → I) :
        (H.mulRight rfl rfl h).symm.trans (B.mulRight rfl rfl h) (s, y) =
          M.α n p _ rfl (H.symm.trans B (s, firstCoords rfl y)) (h (lastCoords rfl y)) := by
      rw [ContinuousMap.HomotopyRel.trans_apply, ContinuousMap.HomotopyRel.trans_apply]
      split_ifs <;> rfl
    refine (key (t 0) (Fin.tail t)).trans (congrArg₂ (M.α n p _ rfl) ?_ ?_)
    · exact congrArg (H.symm.trans B) (Prod.ext (congrArg t (Fin.ext rfl))
        (funext fun i => congrArg t (Fin.ext rfl)))
    · exact congrArg h (funext fun i => congrArg t (Fin.ext (Nat.add_right_comm a i 1)))

/-- **A nullhomotopic first map.** If `f` itself has a nullhomotopy `K`, then the map
`(H·Sᶜ) ∪ (Sᵃ·H̄)` is homotopic to the product of `H ∪ (K·Sᵇ)` and `h`. -/
theorem bracketLoop_homotopic (H : Nullhomotopy (loopProduct M rfl rfl f g))
    {h : GenLoop (Fin c) (R.R p) (R.base p)}
    (H' : Nullhomotopy (loopProduct R.toRightModule rfl rfl g h)) (K : Nullhomotopy f)
    (hd : a + b + 1 + c = a + b + c + 1) : GenLoop.Homotopic (bracketLoop H H')
      (loopProduct M hd rfl (glueNullhomotopies H (K.mulRight rfl rfl g)) h) := by
  rw [← glueNullhomotopies_mulRight]
  refine glue_homotopic_of_square _ _ _ (pointwiseProduct M (Nat.add_assoc n m p).symm
    (K.toContinuousMap.comp ((⟨Prod.fst, continuous_fst⟩ : C(I × I, I)).prodMap
      (firstCoords (Nat.add_assoc a b c).symm)))
    (H'.toContinuousMap.comp ((⟨Prod.snd, continuous_snd⟩ : C(I × I, I)).prodMap
      (lastCoords (Nat.add_assoc a b c).symm)))) (fun s t => ?_) (fun s t => ?_) (fun s t => ?_)
    (fun s t => ?_) fun s t ht => ?_
  · exact congrArg (M.α n (m + p) _ _ · _) (K.apply_zero _)
  · refine (congrArg (M.α n (m + p) _ _ _) (H'.apply_zero _)).trans
      (Eq.trans ?_ (M.α_assoc n m p _ _ _).symm)
    refine congrArg₂ (M.α n (m + p) _ _) rfl (congrArg₂ (R.μ m p _ rfl) ?_ ?_)
    · exact congrArg g (funext fun i => congrArg t (Fin.ext rfl))
    · exact congrArg h (funext fun i => congrArg t (Fin.ext (Nat.add_assoc a b i).symm))
  · exact (congrArg (M.α n (m + p) _ _ · _) (K.apply_one _)).trans (M.α_base_left _ _ _ _ _)
  · exact (congrArg (M.α n (m + p) _ _ _) (H'.apply_one _)).trans (M.α_base_right _ _ _ _ _)
  · rcases mem_boundary_coords (Nat.add_assoc a b c).symm ht with e | e
    · exact (congrArg (M.α n (m + p) _ _ · _) ((K.eq_fst _ e).trans (f.2 _ e))).trans
        (M.α_base_left _ _ _ _ _)
    · exact (congrArg (M.α n (m + p) _ _ _) ((H'.eq_fst _ e).trans
        ((loopProduct R.toRightModule rfl rfl g h).2 _ e))).trans (M.α_base_right _ _ _ _ _)

end Bracket

end ComplementaryLemmas.SymmetricModule
