import Canon.AlgebraicTopology.Operad.Hochschild

open CategoryTheory Opposite Simplicial SigmaObject
open scoped BigOperators

namespace HT.Witnesses.AlgebraicTopology.Operad.Hochschild

section Tuples

variable {G : Type} [Group G]

/-- Partial products `(x₀, x₀x₁, …, x₀⋯xₘ)`. -/
def pp : ∀ m, (Fin (m + 1) → G) → Fin (m + 1) → G := fun m x ↦
  match m, x with
  | 0, x => x
  | m + 1, x => Fin.cons (x 0) fun j ↦ x 0 * pp m (Fin.tail x) j

/-- Successive quotients `(h₀, h₀⁻¹h₁, …)`, inverse to `pp`. -/
def df : ∀ m, (Fin (m + 1) → G) → Fin (m + 1) → G := fun m h ↦
  match m, h with
  | 0, h => h
  | m + 1, h => Fin.cons (h 0) (df m fun j ↦ (h 0)⁻¹ * Fin.tail h j)

theorem df_pp : ∀ m (x : Fin (m + 1) → G), df m (pp m x) = x := fun m x ↦
  match m, x with
  | 0, _ => rfl
  | m + 1, x => by
    simp only [pp, df, Fin.cons_zero, Fin.tail_cons, inv_mul_cancel_left, df_pp m]
    exact Fin.cons_self_tail x

theorem pp_df : ∀ m (h : Fin (m + 1) → G), pp m (df m h) = h := fun m h ↦
  match m, h with
  | 0, _ => rfl
  | m + 1, h => by
    simp only [pp, df, Fin.cons_zero, Fin.tail_cons, pp_df m, mul_inv_cancel_left]
    exact Fin.cons_self_tail h

theorem pp_injective (m : ℕ) : Function.Injective (pp (G := G) m) := fun x y h ↦ by
  rw [← df_pp m x, h, df_pp]

theorem pp_cons (m : ℕ) (b : G) (t : Fin (m + 1) → G) :
    pp (m + 1) (Fin.cons b t) = Fin.cons b fun j ↦ b * pp m t j := rfl

/-- Merge the coordinates `i` and `i + 1`. -/
def mface : ∀ m, Fin (m + 1) → (Fin (m + 2) → G) → Fin (m + 1) → G := fun m ↦
  match m with
  | 0 => fun _ x ↦ Fin.cons (x 0 * x 1) (Fin.tail (Fin.tail x))
  | m + 1 => Fin.cases (fun x ↦ Fin.cons (x 0 * x 1) (Fin.tail (Fin.tail x)))
      fun i x ↦ Fin.cons (x 0) (mface m i (Fin.tail x))

theorem mface_zero (m : ℕ) (x : Fin (m + 2) → G) :
    mface m 0 x = Fin.cons (x 0 * x 1) (Fin.tail (Fin.tail x)) := by
  cases m <;> rfl

theorem mface_succ (m : ℕ) (i : Fin (m + 1)) (x : Fin (m + 3) → G) :
    mface (m + 1) i.succ x = Fin.cons (x 0) (mface m i (Fin.tail x)) := rfl

/-- Insert `1` after the coordinate `i`. -/
def mdeg : ∀ m, Fin (m + 1) → (Fin (m + 2) → G) → Fin (m + 3) → G := fun m ↦
  match m with
  | 0 => fun _ x ↦ Fin.cons (x 0) (Fin.cons 1 (Fin.tail x))
  | m + 1 => Fin.cases (fun x ↦ Fin.cons (x 0) (Fin.cons 1 (Fin.tail x)))
      fun i x ↦ Fin.cons (x 0) (mdeg m i (Fin.tail x))

theorem mdeg_zero (m : ℕ) (x : Fin (m + 2) → G) :
    mdeg m 0 x = Fin.cons (x 0) (Fin.cons 1 (Fin.tail x)) := by
  cases m <;> rfl

theorem mdeg_succ (m : ℕ) (i : Fin (m + 1)) (x : Fin (m + 3) → G) :
    mdeg (m + 1) i.succ x = Fin.cons (x 0) (mdeg m i (Fin.tail x)) := rfl

/-- Merge the last two coordinates. -/
def mlast (m : ℕ) (x : Fin (m + 2) → G) : Fin (m + 1) → G :=
  Fin.snoc (Fin.init (Fin.init x)) (x (Fin.last m).castSucc * x (Fin.last (m + 1)))

theorem succAbove_castSucc_castSucc {m : ℕ} (i : Fin (m + 1)) (j : Fin m) :
    i.castSucc.succAbove j.castSucc = (i.succAbove j).castSucc := by
  ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> simp

theorem predAbove_castSucc_castSucc {m : ℕ} (i : Fin (m + 1)) (j : Fin (m + 2)) :
    i.castSucc.predAbove j.castSucc = (i.predAbove j).castSucc := by
  ext; simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> simp_all <;> omega

theorem pp_mface : ∀ m (i : Fin (m + 1)) (x : Fin (m + 2) → G),
    pp m (mface m i x) = pp (m + 1) x ∘ i.castSucc.succAbove := fun m i x ↦
  match m, i, x with
  | 0, i, x => by
    obtain rfl : i = 0 := Fin.ext (by have := i.2; omega)
    funext j; obtain rfl : j = 0 := Fin.ext (by have := j.2; omega)
    rfl
  | m + 1, i, x => by
    cases i using Fin.cases with
    | zero =>
      rw [mface_zero]
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j => simp [pp, Fin.tail, mul_assoc]
    | succ i =>
      rw [mface_succ]
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        simp only [pp, Fin.cons_zero, Fin.tail_cons, Function.comp_apply]
        rw [← Fin.succ_castSucc, Fin.succ_succAbove_succ, Fin.cons_succ, Fin.cons_succ,
          pp_mface m i]
        rfl

theorem pp_mdeg : ∀ m (i : Fin (m + 1)) (x : Fin (m + 2) → G),
    pp (m + 2) (mdeg m i x) = pp (m + 1) x ∘ i.castSucc.predAbove := fun m i x ↦
  match m, i, x with
  | 0, i, x => by
    obtain rfl : i = 0 := Fin.ext (by have := i.2; omega)
    funext j
    fin_cases j
    · rfl
    · exact mul_one _
    · show x 0 * (1 * x 1) = x 0 * x 1
      rw [one_mul]
  | m + 1, i, x => by
    cases i using Fin.cases with
    | zero =>
      rw [mdeg_zero]
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => exact mul_one _
        | succ j =>
          rw [Function.comp_apply, Fin.castSucc_zero', Fin.predAbove_zero_succ]
          show x 0 * (1 * _) = x 0 * _
          rw [one_mul]; rfl
    | succ i =>
      rw [mdeg_succ]
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        have h1 : i.succ.castSucc.predAbove j.succ = (i.castSucc.predAbove j).succ := by
          rw [← Fin.succ_castSucc, Fin.succ_predAbove_succ]
        rw [Function.comp_apply, h1, pp_cons, Fin.cons_succ, pp_mdeg m i]
        rfl

theorem mlast_snoc (m : ℕ) (u : Fin (m + 1) → G) (c : G) :
    mlast m (Fin.snoc u c) = Fin.snoc (Fin.init u) (u (Fin.last m) * c) := by
  simp only [mlast, Fin.init_snoc, Fin.snoc_castSucc, Fin.snoc_last]

theorem succAbove_castSucc_last {m : ℕ} (i : Fin (m + 1)) :
    i.castSucc.succAbove (Fin.last m) = Fin.last (m + 1) := by
  have := i.2
  ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
  split_ifs <;> simp_all <;> omega

theorem predAbove_castSucc_last {m : ℕ} (i : Fin (m + 1)) :
    i.castSucc.predAbove (Fin.last (m + 2)) = Fin.last (m + 1) := by
  have := i.2
  ext; simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
  split_ifs <;> simp_all <;> omega

theorem pp_snoc : ∀ m (u : Fin (m + 1) → G) (w : G),
    pp (m + 1) (Fin.snoc u w) = Fin.snoc (pp m u) (pp m u (Fin.last m) * w) := fun m u w ↦
  match m, u, w with
  | 0, u, w => by
    funext j
    fin_cases j <;> rfl
  | m + 1, u, w => by
    conv_lhs => rw [← Fin.cons_self_tail u, ← Fin.cons_snoc_eq_snoc_cons, pp_cons,
      pp_snoc m (Fin.tail u) w]
    conv_rhs => rw [← Fin.cons_self_tail u, pp_cons, ← Fin.cons_snoc_eq_snoc_cons]
    congr 1
    funext j
    cases j using Fin.lastCases with
    | last => rw [Fin.snoc_last, Fin.snoc_last, ← Fin.succ_last, Fin.cons_succ, mul_assoc]
    | cast j => simp only [Fin.snoc_castSucc]

/-- Left multiplication of a homogeneous tuple by the first coordinate. -/
def leftF (s : ℕ) (v : Fin (s + 3) → G) : Fin (s + 2) → G := fun j ↦ v 0 * Fin.tail v j

theorem leftF_cons (s : ℕ) (a : G) (v : Fin (s + 2) → G) :
    leftF s (Fin.cons a v) = fun j ↦ a * v j := rfl

end Tuples

theorem discrete_composition {C D : SigmaObject.{0}} (hC : ∀ n, DiscreteTopology (C.obj n))
    (hD : ∀ n, DiscreteTopology (D.obj n)) (n : ℕ) :
    DiscreteTopology ((C.composition D).obj n) :=
  discreteTopology_iff_forall_isOpen.mpr fun _ ↦ isOpen_coinduced.2 (isOpen_discrete _)

/-- A Σ-object concentrated in arity `1`, discrete, whose points are coded injectively by
`m`-tuples in `G`, the relabellings preserving the code. -/
structure Coded (G : Type) (D : SigmaObject.{0}) (m : ℕ) where
  enc : ∀ {n}, D.obj n → Fin m → G
  dec : ∀ {n}, n = 1 → (Fin m → G) → D.obj n
  arity : ∀ {n}, D.obj n → n = 1
  enc_dec : ∀ {n} (h : n = 1) x, enc (dec h x) = x
  enc_inj : ∀ {n} (a b : D.obj n), enc a = enc b → a = b
  enc_relabel : ∀ {k n} (e : Fin k ≃ Fin n) (a : D.obj k), enc (D.relabel e a) = enc a
  discrete : ∀ n, DiscreteTopology (D.obj n)

variable {G : Type}

/-- The map of coded Σ-objects acting on codes by `F`. -/
def codedHom {C D : SigmaObject.{0}} {a b : ℕ} (hC : Coded G C a) (hD : Coded G D b)
    (F : (Fin a → G) → Fin b → G) : C ⟶ D where
  app n := ⟨fun x ↦ hD.dec (hC.arity x) (F (hC.enc x)), by
    have := hC.discrete n; exact continuous_of_discreteTopology⟩
  map_relabel e c := hD.enc_inj _ _ (by
    change hD.enc (hD.dec _ _) = hD.enc (D.relabel e (hD.dec _ _))
    rw [hD.enc_dec, hD.enc_relabel, hD.enc_dec, hC.enc_relabel])

theorem enc_codedHom {C D : SigmaObject.{0}} {a b : ℕ} (hC : Coded G C a) (hD : Coded G D b)
    (F : (Fin a → G) → Fin b → G) {n : ℕ} (x : C.obj n) :
    hD.enc ((codedHom hC hD F).app n x) = F (hC.enc x) :=
  hD.enc_dec _ _

theorem hom_ext_coded {C D : SigmaObject.{0}} {b : ℕ} (hD : Coded G D b) {φ ψ : C ⟶ D}
    (h : ∀ n x, hD.enc (φ.app n x) = hD.enc (ψ.app n x)) : φ = ψ :=
  SigmaObject.Hom.ext (funext fun n ↦ ContinuousMap.ext fun x ↦ hD.enc_inj _ _ (h n x))

theorem enc_idx {D : SigmaObject.{0}} {b k : ℕ} (hD : Coded G D b) {js : Fin k → ℕ}
    (d : ∀ i, D.obj (js i)) {i j : Fin k} (h : i = j) : hD.enc (d i) = hD.enc (d j) := by
  subst h; rfl

theorem fin_eq_of_eq_one {k : ℕ} (hk : k = 1) (i j : Fin k) : i = j :=
  Fin.ext (by have := i.2; have := j.2; omega)

theorem sum_eq_one {k : ℕ} (js : Fin k → ℕ) (hk : k = 1) (hjs : ∀ i, js i = 1) :
    ∑ i, js i = 1 := by
  subst hk; simp [hjs]

/-- `C ∘ D` coded by joining the codes of `c` and `d₀`. -/
def Coded.comp {C D : SigmaObject.{0}} {a b l : ℕ} (hC : Coded G C a) (hD : Coded G D b)
    (join : (Fin a → G) → (Fin b → G) → Fin l → G) (split₁ : (Fin l → G) → Fin a → G)
    (split₂ : (Fin l → G) → Fin b → G) (h₁ : ∀ u v, split₁ (join u v) = u)
    (h₂ : ∀ u v, split₂ (join u v) = v) (h₃ : ∀ x, join (split₁ x) (split₂ x) = x) :
    Coded G (C.composition D) l where
  enc := Quot.lift (fun z ↦ join (hC.enc z.2.1)
      (hD.enc (z.2.2 ⟨0, by have := hC.arity z.2.1; omega⟩))) (by
    rintro ⟨⟨⟨k, js⟩, ρ⟩, c, d⟩ ⟨⟨⟨k', js'⟩, ρ'⟩, c', d'⟩ ⟨e, ⟨f, τ, -, hc, hd⟩, -⟩
    replace hc : c = C.relabel f c' := hc
    replace hd : ∀ i, d (f i) = D.relabel (τ i) (d' i) := hd
    have hk : k = 1 := hC.arity c
    have hk' : k' = 1 := hC.arity c'
    subst hk hk'
    change join (hC.enc c) (hD.enc (d _)) = join (hC.enc c') (hD.enc (d' _))
    rw [hc, hC.enc_relabel, enc_idx hD d (fin_eq_of_eq_one rfl _ (f 0)), hd, hD.enc_relabel]
    rfl)
  dec h x := compositionMk (fun _ : Fin 1 ↦ 1) (hC.dec rfl (split₁ x))
    (fun _ ↦ hD.dec rfl (split₂ x)) (finCongr (by simp [h]))
  arity {n} z := by
    induction z using Quot.ind with | mk z => ?_
    obtain ⟨⟨⟨k, js⟩, ρ⟩, c, d⟩ := z
    have hk : k = 1 := hC.arity c
    subst hk
    have : ∑ i, js i = n := Fin.equiv_iff_eq.mp ⟨ρ⟩
    rw [sum_eq_one js rfl fun i ↦ hD.arity (d i)] at this
    exact this.symm
  enc_dec h x := by
    change join (hC.enc (hC.dec _ _)) (hD.enc (hD.dec _ _)) = x
    rw [hC.enc_dec, hD.enc_dec, h₃]
  enc_inj {n} z z' h := by
    induction z using Quot.ind with | mk z => ?_
    induction z' using Quot.ind with | mk z' => ?_
    obtain ⟨⟨⟨k, js⟩, ρ⟩, c, d⟩ := z
    obtain ⟨⟨⟨k', js'⟩, ρ'⟩, c', d'⟩ := z'
    have hk : k = 1 := hC.arity c
    have hk' : k' = 1 := hC.arity c'
    subst hk hk'
    change join (hC.enc c) (hD.enc (d _)) = join (hC.enc c') (hD.enc (d' _)) at h
    have hc := hC.enc_inj _ _ (by simpa [h₁] using congrArg split₁ h)
    have hd : hD.enc (d 0) = hD.enc (d' 0) := by simpa [h₂] using congrArg split₂ h
    have hjs : ∀ i, js i = 1 := fun i ↦ hD.arity (d i)
    have hjs' : ∀ i, js' i = 1 := fun i ↦ hD.arity (d' i)
    have hs : ∑ i, js i = 1 := sum_eq_one js rfl hjs
    subst hc
    refine Quot.sound ⟨ρ'.trans ρ.symm, ⟨Equiv.refl _, fun i ↦ finCongr ((hjs' i).trans
      (hjs i).symm), Equiv.ext fun x ↦ fin_eq_of_eq_one hs _ _, (C.relabel_refl _).symm,
      fun i ↦ ?_⟩, Equiv.ext fun x ↦ by simp⟩
    refine hD.enc_inj _ _ ?_
    rw [hD.enc_relabel]
    obtain rfl : i = 0 := fin_eq_of_eq_one rfl _ _
    exact hd
  enc_relabel _ z := by
    induction z using Quot.ind
    rfl
  discrete := discrete_composition hC.discrete hD.discrete

theorem Coded.enc_mk {C D : SigmaObject.{0}} {a b l : ℕ} (hC : Coded G C a) (hD : Coded G D b)
    (join : (Fin a → G) → (Fin b → G) → Fin l → G) (split₁ : (Fin l → G) → Fin a → G)
    (split₂ : (Fin l → G) → Fin b → G) (h₁ h₂ h₃) {k n : ℕ} (js : Fin k → ℕ) (c : C.obj k)
    (d : ∀ i, D.obj (js i)) (ρ : Fin (∑ i, js i) ≃ Fin n) (i : Fin k) :
    (hC.comp hD join split₁ split₂ h₁ h₂ h₃).enc (compositionMk js c d ρ) =
      join (hC.enc c) (hD.enc (d i)) :=
  congrArg (join _) (enc_idx hD d (fin_eq_of_eq_one (hC.arity c) _ _))

theorem Coded.enc_compositionMap {C D C' D' : SigmaObject.{0}} {a b l : ℕ} (hC : Coded G C a)
    (hD : Coded G D b) (hC' : Coded G C' a) (hD' : Coded G D' b)
    (join : (Fin a → G) → (Fin b → G) → Fin l → G) (split₁ : (Fin l → G) → Fin a → G)
    (split₂ : (Fin l → G) → Fin b → G) (h₁ h₂ h₃) (φ : C ⟶ C') (ψ : D ⟶ D')
    (Fφ : (Fin a → G) → Fin a → G) (Fψ : (Fin b → G) → Fin b → G)
    (hφ : ∀ n c, hC'.enc (φ.app n c) = Fφ (hC.enc c))
    (hψ : ∀ n d, hD'.enc (ψ.app n d) = Fψ (hD.enc d)) {n : ℕ} (z : (C.composition D).obj n) :
    (hC'.comp hD' join split₁ split₂ h₁ h₂ h₃).enc ((compositionMap φ ψ).app n z) =
      join (Fφ (split₁ ((hC.comp hD join split₁ split₂ h₁ h₂ h₃).enc z)))
        (Fψ (split₂ ((hC.comp hD join split₁ split₂ h₁ h₂ h₃).enc z))) := by
  induction z using Quot.ind with | mk z => ?_
  obtain ⟨⟨⟨k, js⟩, ρ⟩, c, d⟩ := z
  change join (hC'.enc (φ.app _ c)) (hD'.enc (ψ.app _ (d _))) =
    join (Fφ (split₁ (join (hC.enc c) (hD.enc (d _))))) (Fψ (split₂ (join _ _)))
  rw [h₁, h₂, hφ, hψ]
  rfl

/-- `C ∘ D` for `C` coded by one coordinate. -/
def Coded.cons {C D : SigmaObject.{0}} {b : ℕ} (hC : Coded G C 1) (hD : Coded G D b) :
    Coded G (C.composition D) (b + 1) :=
  hC.comp hD (fun u v ↦ Fin.cons (u 0) v) (fun x _ ↦ x 0) Fin.tail
    (fun u _ ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl)
    (fun _ _ ↦ Fin.tail_cons _ _) (fun x ↦ Fin.cons_self_tail x)

theorem Coded.enc_cons_mk {C D : SigmaObject.{0}} {b : ℕ} (hC : Coded G C 1) (hD : Coded G D b)
    {k n : ℕ} (js : Fin k → ℕ) (c : C.obj k) (d : ∀ i, D.obj (js i))
    (ρ : Fin (∑ i, js i) ≃ Fin n) :
    (hC.cons hD).enc (compositionMk js c d ρ) =
      Fin.cons (hC.enc c 0) (hD.enc (d ⟨0, by have := hC.arity c; omega⟩)) := rfl

/-- `C ∘ D` for `D` coded by one coordinate. -/
def Coded.snoc {C D : SigmaObject.{0}} {a : ℕ} (hC : Coded G C a) (hD : Coded G D 1) :
    Coded G (C.composition D) (a + 1) :=
  hC.comp hD (fun u v ↦ Fin.snoc u (v 0)) Fin.init (fun x _ ↦ x (Fin.last _))
    (fun _ _ ↦ Fin.init_snoc _ _)
    (fun u _ ↦ funext fun i ↦ by rw [Subsingleton.elim i 0, Fin.snoc_last])
    (fun x ↦ Fin.snoc_init_self x)

theorem Coded.enc_snoc_mk {C D : SigmaObject.{0}} {a : ℕ} (hC : Coded G C a) (hD : Coded G D 1)
    {k n : ℕ} (js : Fin k → ℕ) (c : C.obj k) (d : ∀ i, D.obj (js i))
    (ρ : Fin (∑ i, js i) ≃ Fin n) :
    (hC.snoc hD).enc (compositionMk js c d ρ) =
      Fin.snoc (hC.enc c) (hD.enc (d ⟨0, by have := hC.arity c; omega⟩) 0) := rfl

section Group

variable (G) [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- `G` as an unreduced operad: `C[1] = G`, `C[n] = ∅` for `n ≠ 1`, composition the product. -/
def gOp : UnreducedOperad.{0} where
  ops n := {_g : G // n = 1}
  one := ⟨1, rfl⟩
  relabel e x := ⟨x.1, (Fin.equiv_iff_eq.mp ⟨e⟩).symm.trans x.2⟩
  comp js c d := ⟨c.1 * (d ⟨0, by have := c.2; omega⟩).1,
    sum_eq_one js c.2 fun i ↦ (d i).2⟩
  continuous_relabel _ := continuous_of_discreteTopology
  continuous_comp _ := continuous_of_discreteTopology
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  one_comp _ := Subtype.ext (one_mul _)
  comp_one _ := Subtype.ext (mul_one _)
  comp_assoc js ls c d e := Subtype.ext (by
    have hk := c.2
    subst hk
    have hs : ∑ i, js i = 1 := sum_eq_one js rfl fun i ↦ (d i).2
    change c.1 * (d _).1 * (e _).1 = c.1 * ((d _).1 * (e _).1)
    rw [mul_assoc]
    exact congrArg (fun m ↦ c.1 * ((d _).1 * (e m).1)) (fin_eq_of_eq_one hs _ _))
  comp_relabel_left e js c d := Subtype.ext (by
    have hk := c.2
    subst hk
    change c.1 * (d _).1 = c.1 * (d (e _)).1
    exact congrArg (fun i ↦ c.1 * (d i).1)
      (fin_eq_of_eq_one (Fin.equiv_iff_eq.mp ⟨e⟩).symm _ _))
  comp_relabel_right _ _ _ _ _ := rfl

instance (n : ℕ) : DiscreteTopology ((gOp G).ops n) :=
  inferInstanceAs (DiscreteTopology {_g : G // n = 1})

/-- `G` as a Σ-object. -/
abbrev gSeq : SigmaObject.{0} := (gOp G).toSigmaObject

instance (n : ℕ) : DiscreteTopology ((gSeq G).obj n) :=
  inferInstanceAs (DiscreteTopology {_g : G // n = 1})

/-- The code of `gSeq`: one coordinate. -/
def codeG : Coded G (gSeq G) 1 where
  enc x _ := x.1
  dec h x := ⟨x 0, h⟩
  arity x := x.2
  enc_dec _ x := funext fun i ↦ by rw [Subsingleton.elim i 0]
  enc_inj _ _ h := Subtype.ext (congrFun h 0)
  enc_relabel _ _ := rfl
  discrete _ := inferInstanceAs (DiscreteTopology {_g : G // _})

/-- The code of the unit Σ-object: no coordinates. -/
def codeUnit : Coded G SigmaObject.unit.{0} 0 where
  enc _ := Fin.elim0
  dec h _ := ⟨⟨⟩, h⟩
  arity x := x.2
  enc_dec _ _ := funext fun i ↦ i.elim0
  enc_inj _ _ _ := Subtype.ext rfl
  enc_relabel _ _ := rfl
  discrete _ := inferInstanceAs (DiscreteTopology {_x : PUnit.{1} // _})

/-- `G` as a `∘`-monoid: `η = 1`, `μ[g; h] = gh`. -/
def gMon : (gSeq G).CompMonoid where
  one := codedHom (codeUnit G) (codeG G) fun _ _ ↦ 1
  mul := codedHom ((codeG G).cons (codeG G)) (codeG G) fun x _ ↦ x 0 * x 1
  one_mul c := Subtype.ext (one_mul _)
  mul_one c := Subtype.ext (mul_one _)
  mul_assoc {k} js ls c d e := Subtype.ext (by
    have hk := c.2
    subst hk
    have hs : ∑ i, js i = 1 := sum_eq_one js rfl fun i ↦ (d i).2
    change c.1 * (d _).1 * (e _).1 = c.1 * ((d _).1 * (e _).1)
    rw [mul_assoc]
    exact congrArg (fun m ↦ c.1 * ((d _).1 * (e m).1)) (fin_eq_of_eq_one hs _ _))

theorem gMon_mul_val {k n : ℕ} (js : Fin k → ℕ) (c : (gSeq G).obj k)
    (d : ∀ i, (gSeq G).obj (js i)) (ρ : Fin (∑ i, js i) ≃ Fin n) :
    ((gMon G).mul.app n (compositionMk js c d ρ)).1 =
      c.1 * (d ⟨0, by have := c.2; omega⟩).1 := rfl

theorem codeG_enc {n : ℕ} (x : (gSeq G).obj n) : (codeG G).enc x = fun _ ↦ x.1 := rfl

end Group

section Bar

variable (G) [Group G] [TopologicalSpace G] [DiscreteTopology G]

omit [Group G] [TopologicalSpace G] [DiscreteTopology G] in
theorem comp_app' {X Y Z : SigmaObject.{0}} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (n : ℕ) (x : X.obj n) :
    (φ ≫ ψ).app n x = ψ.app n (φ.app n x) := rfl

omit [Group G] [TopologicalSpace G] [DiscreteTopology G] in
theorem compositionMap_mk {C C' D D' : SigmaObject.{0}} (φ : C ⟶ C') (ψ : D ⟶ D') {k n : ℕ}
    (js : Fin k → ℕ) (c : C.obj k) (d : ∀ i, D.obj (js i)) (ρ : Fin (∑ i, js i) ≃ Fin n) :
    (compositionMap φ ψ).app n (compositionMk js c d ρ) =
      compositionMk js (φ.app _ c) (fun i ↦ ψ.app _ (d i)) ρ := rfl

omit [Group G] [TopologicalSpace G] [DiscreteTopology G] in
theorem enc_compositionMap_cons {C D C' D' : SigmaObject.{0}} {b b' : ℕ} (hC : Coded G C 1)
    (hD : Coded G D b) (hC' : Coded G C' 1) (hD' : Coded G D' b') (φ : C ⟶ C') (ψ : D ⟶ D')
    (Fφ : (Fin 1 → G) → Fin 1 → G) (Fψ : (Fin b → G) → Fin b' → G)
    (hφ : ∀ n c, hC'.enc (φ.app n c) = Fφ (hC.enc c))
    (hψ : ∀ n d, hD'.enc (ψ.app n d) = Fψ (hD.enc d)) {n : ℕ} (z : (C.composition D).obj n) :
    (hC'.cons hD').enc ((compositionMap φ ψ).app n z) =
      Fin.cons (Fφ (fun _ ↦ (hC.cons hD).enc z 0) 0) (Fψ (Fin.tail ((hC.cons hD).enc z))) := by
  induction z using Quot.ind with | mk z => ?_
  obtain ⟨⟨⟨k, js⟩, ρ⟩, c, d⟩ := z
  have hk : k = 1 := hC.arity c
  subst hk
  change (hC'.cons hD').enc ((compositionMap φ ψ).app n (compositionMk js c d ρ)) =
    Fin.cons (Fφ (fun _ ↦ (hC.cons hD).enc (compositionMk js c d ρ) 0) 0)
      (Fψ (Fin.tail ((hC.cons hD).enc (compositionMk js c d ρ))))
  rw [compositionMap_mk, Coded.enc_cons_mk, Coded.enc_cons_mk, hφ, hψ, Fin.tail_cons,
    Fin.cons_zero]
  congr 3
  funext i
  rw [Subsingleton.elim i 0]

omit [Group G] [TopologicalSpace G] [DiscreteTopology G] in
theorem enc_compositionMap_snoc {C D C' D' : SigmaObject.{0}} {a a' : ℕ} (hC : Coded G C a)
    (hD : Coded G D 1) (hC' : Coded G C' a') (hD' : Coded G D' 1) (φ : C ⟶ C') (ψ : D ⟶ D')
    (Fφ : (Fin a → G) → Fin a' → G) (Fψ : (Fin 1 → G) → Fin 1 → G)
    (hφ : ∀ n c, hC'.enc (φ.app n c) = Fφ (hC.enc c))
    (hψ : ∀ n d, hD'.enc (ψ.app n d) = Fψ (hD.enc d)) {n : ℕ} (z : (C.composition D).obj n) :
    (hC'.snoc hD').enc ((compositionMap φ ψ).app n z) =
      Fin.snoc (Fφ (Fin.init ((hC.snoc hD).enc z)))
        (Fψ (fun _ ↦ (hC.snoc hD).enc z (Fin.last _)) 0) := by
  induction z using Quot.ind with | mk z => ?_
  obtain ⟨⟨⟨k, js⟩, ρ⟩, c, d⟩ := z
  have hk : k = 1 := hC.arity c
  subst hk
  change (hC'.snoc hD').enc ((compositionMap φ ψ).app n (compositionMk js c d ρ)) =
    Fin.snoc (Fφ (Fin.init ((hC.snoc hD).enc (compositionMk js c d ρ))))
      (Fψ (fun _ ↦ (hC.snoc hD).enc (compositionMk js c d ρ) (Fin.last _)) 0)
  rw [compositionMap_mk, Coded.enc_snoc_mk, Coded.enc_snoc_mk, hφ, hψ, Fin.init_snoc,
    Fin.snoc_last]
  congr 2
  funext i
  rw [Subsingleton.elim i 0]

omit [Group G] [TopologicalSpace G] [DiscreteTopology G] in
/-- `AssocLaw α β γ δ` holds as soon as it holds on the codes. -/
theorem assocLaw_of_code {P Q R S T U : SigmaObject.{0}} {p q r s u t lPQ lSR lQR lPU : ℕ}
    (hP : Coded G P p) (hQ : Coded G Q q) (hR : Coded G R r) (hS : Coded G S s)
    (hU : Coded G U u) (hT : Coded G T t)
    (hPQ : Coded G (P.composition Q) lPQ) (hSR : Coded G (S.composition R) lSR)
    (hQR : Coded G (Q.composition R) lQR) (hPU : Coded G (P.composition U) lPU)
    (jPQ : (Fin p → G) → (Fin q → G) → Fin lPQ → G)
    (jSR : (Fin s → G) → (Fin r → G) → Fin lSR → G)
    (jQR : (Fin q → G) → (Fin r → G) → Fin lQR → G)
    (jPU : (Fin p → G) → (Fin u → G) → Fin lPU → G)
    (mkPQ : ∀ {k n} js c d (ρ : Fin _ ≃ Fin n) (i : Fin k),
      hPQ.enc (compositionMk js c d ρ) = jPQ (hP.enc c) (hQ.enc (d i)))
    (mkSR : ∀ {k n} js c d (ρ : Fin _ ≃ Fin n) (i : Fin k),
      hSR.enc (compositionMk js c d ρ) = jSR (hS.enc c) (hR.enc (d i)))
    (mkQR : ∀ {k n} js c d (ρ : Fin _ ≃ Fin n) (i : Fin k),
      hQR.enc (compositionMk js c d ρ) = jQR (hQ.enc c) (hR.enc (d i)))
    (mkPU : ∀ {k n} js c d (ρ : Fin _ ≃ Fin n) (i : Fin k),
      hPU.enc (compositionMk js c d ρ) = jPU (hP.enc c) (hU.enc (d i)))
    {α : P.composition Q ⟶ S} {β : S.composition R ⟶ T} {γ : Q.composition R ⟶ U}
    {δ : P.composition U ⟶ T} (Fα : (Fin lPQ → G) → Fin s → G)
    (Fβ : (Fin lSR → G) → Fin t → G) (Fγ : (Fin lQR → G) → Fin u → G)
    (Fδ : (Fin lPU → G) → Fin t → G)
    (hα : ∀ n x, hS.enc (α.app n x) = Fα (hPQ.enc x))
    (hβ : ∀ n x, hT.enc (β.app n x) = Fβ (hSR.enc x))
    (hγ : ∀ n x, hU.enc (γ.app n x) = Fγ (hQR.enc x))
    (hδ : ∀ n x, hT.enc (δ.app n x) = Fδ (hPU.enc x))
    (H : ∀ a b c, Fβ (jSR (Fα (jPQ a b)) c) = Fδ (jPU a (Fγ (jQR b c)))) :
    AssocLaw α β γ δ := by
  intro k js ls c d e
  have hk : k = 1 := hP.arity c
  subst hk
  have hj : js 0 = 1 := hQ.arity (d 0)
  refine hT.enc_inj _ _ ?_
  rw [hT.enc_relabel, hβ, mkSR _ _ _ _ (finSigmaFinEquiv ⟨0, ⟨0, by omega⟩⟩), hα,
    mkPQ _ _ _ _ 0, hδ, mkPU _ _ _ _ 0]
  beta_reduce
  rw [hγ, mkQR _ _ _ _ ⟨0, by omega⟩]
  exact H _ _ _

/-- Level `s` of the bar construction: `(y, z) ∈ G^{s+1} × G`, in arity `1`. -/
def xSeq (s : ℕ) : SigmaObject.{0} where
  obj n := {_p : (Fin (s + 1) → G) × G // n = 1}
  relabel e x := ⟨x.1, (Fin.equiv_iff_eq.mp ⟨e⟩).symm.trans x.2⟩
  continuous_relabel _ := continuous_of_discreteTopology
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl

instance (s n : ℕ) : DiscreteTopology ((xSeq G s).obj n) :=
  inferInstanceAs (DiscreteTopology {_p : (Fin (s + 1) → G) × G // n = 1})

/-- The two-sided bar construction of `G` in homogeneous coordinates: `θ` acts on `y` by
precomposition and fixes `z`. -/
def barX : SimplicialObject SigmaObject.{0} where
  obj Δ := xSeq G Δ.unop.len
  map θ := ⟨fun _ ↦ ⟨fun p ↦ ⟨(p.1.1 ∘ θ.unop.toOrderHom, p.1.2), p.2⟩,
    continuous_of_discreteTopology⟩, fun _ _ ↦ rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance (Δ : SimplexCategoryᵒᵖ) (n : ℕ) : DiscreteTopology (((barX G).obj Δ).obj n) :=
  inferInstanceAs (DiscreteTopology {_p : (Fin (Δ.unop.len + 1) → G) × G // n = 1})

/-- The code of `B_s`: the homogeneous tuple `(y₀, …, y_s, z)`. -/
def codeB (s : ℕ) : Coded G ((barX G) _⦋s⦌) (s + 2) where
  enc p := Fin.snoc (α := fun _ ↦ G) p.1.1 p.1.2
  dec h x := ⟨(Fin.init x, x (Fin.last _)), h⟩
  arity p := p.2
  enc_dec _ x := Fin.snoc_init_self x
  enc_inj a b h := Subtype.ext (Prod.ext (by simpa using congrArg Fin.init h)
    (by simpa using congrFun h (Fin.last _)))
  enc_relabel _ _ := rfl
  discrete _ := inferInstance

/-- The code of `A^{∘(s+1)}`: its `s + 1` factors. -/
def codeIter : ∀ s, Coded G (iterComposition (gSeq G) (gSeq G) s) (s + 1) := fun s ↦
  match s with
  | 0 => codeG G
  | s + 1 => (codeG G).cons (codeIter s)

/-- The code of `M ∘ A^{∘s} ∘ N`. -/
def codeM (s : ℕ) :
    Coded G ((gSeq G).composition (iterComposition (gSeq G) (gSeq G) s)) (s + 2) :=
  (codeG G).cons (codeIter G s)

/-- `B_s ≅ G ∘ G^{∘s} ∘ G`: successive quotients one way, partial products the other. -/
def barIso (s : ℕ) :
    (barX G) _⦋s⦌ ≅ (gSeq G).composition (iterComposition (gSeq G) (gSeq G) s) where
  hom := codedHom (codeB G s) (codeM G s) (df (s + 1))
  inv := codedHom (codeM G s) (codeB G s) (pp (s + 1))
  hom_inv_id := hom_ext_coded (codeB G s) fun n x ↦ by
    change (codeB G s).enc ((codedHom (codeM G s) (codeB G s) (pp (s + 1))).app n
      ((codedHom (codeB G s) (codeM G s) (df (s + 1))).app n x)) = (codeB G s).enc x
    rw [enc_codedHom, enc_codedHom, pp_df]
  inv_hom_id := hom_ext_coded (codeM G s) fun n x ↦ by
    change (codeM G s).enc ((codedHom (codeB G s) (codeM G s) (df (s + 1))).app n
      ((codedHom (codeM G s) (codeB G s) (pp (s + 1))).app n x)) = (codeM G s).enc x
    rw [enc_codedHom, enc_codedHom, df_pp]

theorem enc_barIso_hom (s n : ℕ) (x) :
    (codeM G s).enc ((barIso G s).hom.app n x) = df (s + 1) ((codeB G s).enc x) :=
  enc_codedHom _ _ _ _

theorem enc_barIso_inv (s n : ℕ) (x) :
    (codeB G s).enc ((barIso G s).inv.app n x) = pp (s + 1) ((codeM G s).enc x) :=
  enc_codedHom _ _ _ _

theorem enc_delta (s : ℕ) (i : Fin (s + 2)) (n : ℕ) (x) :
    (codeB G s).enc (((barX G).δ i).app n x) =
      (codeB G (s + 1)).enc x ∘ i.castSucc.succAbove := by
  change Fin.snoc (α := fun _ ↦ G) (x.1.1 ∘ i.succAbove) x.1.2 = _
  funext j
  cases j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, Function.comp_apply, succAbove_castSucc_last]
    exact (Fin.snoc_last (α := fun _ ↦ G) _ _).symm
  | cast j => rw [Fin.snoc_castSucc, Function.comp_apply, Function.comp_apply,
      succAbove_castSucc_castSucc]; exact (Fin.snoc_castSucc (α := fun _ ↦ G) _ _ _).symm

theorem enc_sigma (s : ℕ) (i : Fin (s + 1)) (n : ℕ) (x) :
    (codeB G (s + 1)).enc (((barX G).σ i).app n x) =
      (codeB G s).enc x ∘ i.castSucc.predAbove := by
  change Fin.snoc (α := fun _ ↦ G) (x.1.1 ∘ i.predAbove) x.1.2 = _
  funext j
  cases j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, Function.comp_apply, predAbove_castSucc_last]
    exact (Fin.snoc_last (α := fun _ ↦ G) _ _).symm
  | cast j => rw [Fin.snoc_castSucc, Function.comp_apply, Function.comp_apply,
      predAbove_castSucc_castSucc]; exact (Fin.snoc_castSucc (α := fun _ ↦ G) _ _ _).symm

theorem face_eq (s : ℕ) (i : Fin (s + 2)) :
    (barIso G (s + 1)).inv ≫ (barX G).δ i ≫ (barIso G s).hom =
      codedHom (codeM G (s + 1)) (codeM G s) (mface (s + 1) i) :=
  hom_ext_coded (codeM G s) fun n x ↦ by
    change (codeM G s).enc ((barIso G s).hom.app n (((barX G).δ i).app n
      ((barIso G (s + 1)).inv.app n x))) = _
    rw [enc_barIso_hom, enc_delta, enc_barIso_inv, enc_codedHom, ← pp_mface, df_pp]

theorem degeneracy_eq (s : ℕ) (i : Fin (s + 1)) :
    (barIso G s).inv ≫ (barX G).σ i ≫ (barIso G (s + 1)).hom =
      codedHom (codeM G s) (codeM G (s + 1)) (mdeg s i) :=
  hom_ext_coded (codeM G (s + 1)) fun n x ↦ by
    change (codeM G (s + 1)).enc ((barIso G (s + 1)).hom.app n (((barX G).σ i).app n
      ((barIso G s).inv.app n x))) = _
    rw [enc_barIso_hom, enc_sigma, enc_barIso_inv, enc_codedHom, ← pp_mdeg, df_pp]

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem consMk {C D : SigmaObject.{0}} {b : ℕ} (hC : Coded G C 1) (hD : Coded G D b) {k n : ℕ}
    (js : Fin k → ℕ) (c : C.obj k) (d : ∀ i, D.obj (js i)) (ρ : Fin (∑ i, js i) ≃ Fin n)
    (i : Fin k) :
    (hC.cons hD).enc (compositionMk js c d ρ) = Fin.cons (hC.enc c 0) (hD.enc (d i)) :=
  Coded.enc_mk _ _ _ _ _ _ _ _ _ _ _ _ i

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem snocMk {C D : SigmaObject.{0}} {a : ℕ} (hC : Coded G C a) (hD : Coded G D 1) {k n : ℕ}
    (js : Fin k → ℕ) (c : C.obj k) (d : ∀ i, D.obj (js i)) (ρ : Fin (∑ i, js i) ≃ Fin n)
    (i : Fin k) :
    (hC.snoc hD).enc (compositionMk js c d ρ) = Fin.snoc (hC.enc c) (hD.enc (d i) 0) :=
  Coded.enc_mk _ _ _ _ _ _ _ _ _ _ _ _ i

theorem enc_mul {n : ℕ} (x : ((gSeq G).composition (gSeq G)).obj n) :
    (codeG G).enc ((gMon G).mul.app n x) =
      (fun v _ ↦ v 0 * v 1) (((codeG G).cons (codeG G)).enc x) :=
  enc_codedHom ((codeG G).cons (codeG G)) (codeG G) (fun v _ ↦ v 0 * v 1) x

theorem assoc_face_zero (s : ℕ) :
    AssocLaw (R := iterComposition (gSeq G) (gSeq G) s) (gMon G).mul (𝟙 _) (𝟙 _)
      (codedHom (codeM G (s + 1)) (codeM G s) (mface (s + 1) 0)) :=
  assocLaw_of_code G (codeG G) (codeG G) (codeIter G s) (codeG G) (codeIter G (s + 1))
    (codeM G s) ((codeG G).cons (codeG G)) (codeM G s) (codeM G s) (codeM G (s + 1))
    (fun u v ↦ Fin.cons (u 0) v) (fun u v ↦ Fin.cons (u 0) v) (fun u v ↦ Fin.cons (u 0) v)
    (fun u v ↦ Fin.cons (u 0) v) (consMk G _ _) (consMk G _ _) (consMk G _ _) (consMk G _ _)
    (fun x _ ↦ x 0 * x 1) id id (mface (s + 1) 0) (fun _ x ↦ enc_mul G x)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ enc_codedHom _ _ _ _) fun a b c ↦ by
      rw [mface_zero]; rfl

theorem isBarFaceSucc_mface : ∀ (s : ℕ) (j : Fin (s + 1)),
    IsBarFaceSucc (gMon G).mul (gMon G).mul (gSeq G) s j
      (codedHom (codeM G (s + 1)) (codeM G s) (mface (s + 1) j.succ)) :=
  fun s j ↦ match s, j with
  | 0, j => by
    obtain rfl : j = 0 := fin_eq_of_eq_one rfl _ _
    show _ = compositionMap (𝟙 _) (gMon G).mul
    refine hom_ext_coded (codeM G 0) fun n x ↦ ?_
    rw [enc_codedHom]
    refine ((enc_compositionMap_cons G (codeG G) ((codeG G).cons (codeG G)) (codeG G) (codeG G)
      _ _ id (fun x _ ↦ x 0 * x 1) (fun _ _ ↦ rfl) (fun _ x ↦ enc_mul G x) x).trans
      ?_).symm
    funext j
    fin_cases j <;> rfl
  | s + 1, j => ⟨codedHom (codeM G (s + 1)) (codeM G s) (mface (s + 1) j),
    hom_ext_coded (codeM G (s + 1)) fun n x ↦ by
      rw [enc_codedHom]
      refine ((enc_compositionMap_cons G (codeG G) (codeM G (s + 1)) (codeG G)
        (codeM G s) _ _ id (mface (s + 1) j) (fun _ _ ↦ rfl)
        (fun _ _ ↦ enc_codedHom _ _ _ _) x).trans ?_).symm
      rw [mface_succ]; rfl,
    by
      cases j using Fin.cases with
      | zero => exact assoc_face_zero G s
      | succ j => exact isBarFaceSucc_mface s j⟩

theorem isUnitInsertion_mdeg (s : ℕ) :
    IsUnitInsertion (N := gSeq G) (gMon G).one (gSeq G) s
      (codedHom (codeM G s) (codeM G (s + 1)) (mdeg s 0)) := by
  intro k js p t
  have hk : k = 1 := p.2
  subst hk
  refine (codeM G (s + 1)).enc_inj _ _ ?_
  rw [enc_codedHom, mdeg_zero]
  rfl

theorem isBarDegeneracySucc_mdeg : ∀ (s : ℕ) (j : Fin s),
    IsBarDegeneracySucc (N := gSeq G) (gMon G).one (gSeq G) s j
      (codedHom (codeM G s) (codeM G (s + 1)) (mdeg s j.succ)) :=
  fun s j ↦ match s, j with
  | 0, j => j.elim0
  | s + 1, j => ⟨codedHom (codeM G s) (codeM G (s + 1)) (mdeg s j),
    hom_ext_coded (codeM G (s + 2)) fun n x ↦ by
      rw [enc_codedHom]
      refine ((enc_compositionMap_cons G (codeG G) (codeM G s) (codeG G)
        (codeM G (s + 1)) _ _ id (mdeg s j) (fun _ _ ↦ rfl)
        (fun _ _ ↦ enc_codedHom _ _ _ _) x).trans ?_).symm
      rw [mdeg_succ]; rfl,
    by
      cases j using Fin.cases with
      | zero => exact isUnitInsertion_mdeg G s
      | succ j => exact isBarDegeneracySucc_mdeg s j⟩

/-- The `G`-bimodule structure of `B_s`: `g` multiplies `(y, z)` on the left, and `z` on the
right. -/
def bimodX (s : ℕ) : (gMon G).Bimodule ((barX G) _⦋s⦌) where
  left := codedHom ((codeG G).cons (codeB G s)) (codeB G s) (leftF s)
  right := codedHom ((codeB G s).snoc (codeG G)) (codeB G s) (mlast (s + 1))
  left_one {j} m := (codeB G s).enc_inj _ _ (by
    rw [enc_codedHom, consMk G (codeG G) (codeB G s) (fun _ : Fin 1 ↦ j) _ _ _ 0,
      (codeB G s).enc_relabel]
    funext i; exact one_mul _)
  right_one {k} m := (codeB G s).enc_inj _ _ (by
    have hk : k = 1 := (codeB G s).arity m
    subst hk
    rw [enc_codedHom, snocMk G (codeB G s) (codeG G) (fun _ : Fin 1 ↦ 1) _ _ _ 0,
      (codeB G s).enc_relabel, mlast_snoc]
    exact (congrArg _ (mul_one _)).trans (Fin.snoc_init_self _))
  left_assoc := assocLaw_of_code G (codeG G) (codeG G) (codeB G s) (codeG G) (codeB G s)
    (codeB G s) ((codeG G).cons (codeG G)) ((codeG G).cons (codeB G s))
    ((codeG G).cons (codeB G s)) ((codeG G).cons (codeB G s)) (fun u v ↦ Fin.cons (u 0) v)
    (fun u v ↦ Fin.cons (u 0) v) (fun u v ↦ Fin.cons (u 0) v) (fun u v ↦ Fin.cons (u 0) v)
    (consMk G _ _) (consMk G _ _) (consMk G _ _) (consMk G _ _)
    (fun x _ ↦ x 0 * x 1) (leftF s) (leftF s) (leftF s) (fun _ x ↦ enc_mul G x)
    (fun _ _ ↦ enc_codedHom _ _ _ _) (fun _ _ ↦ enc_codedHom _ _ _ _)
    (fun _ _ ↦ enc_codedHom _ _ _ _) fun a b c ↦ by funext j; exact mul_assoc _ _ _
  right_assoc := assocLaw_of_code G (codeB G s) (codeG G) (codeG G) (codeB G s) (codeG G)
    (codeB G s) ((codeB G s).snoc (codeG G)) ((codeB G s).snoc (codeG G))
    ((codeG G).cons (codeG G)) ((codeB G s).snoc (codeG G)) (fun u v ↦ Fin.snoc u (v 0))
    (fun u v ↦ Fin.snoc u (v 0)) (fun u v ↦ Fin.cons (u 0) v) (fun u v ↦ Fin.snoc u (v 0))
    (snocMk G _ _) (snocMk G _ _) (consMk G _ _) (snocMk G _ _)
    (mlast (s + 1)) (mlast (s + 1)) (fun x _ ↦ x 0 * x 1) (mlast (s + 1))
    (fun _ _ ↦ enc_codedHom _ _ _ _) (fun _ _ ↦ enc_codedHom _ _ _ _)
    (fun _ x ↦ enc_mul G x) (fun _ _ ↦ enc_codedHom _ _ _ _) fun a b c ↦ by
      rw [mlast_snoc, mlast_snoc, mlast_snoc, Fin.init_snoc, Fin.snoc_last, mul_assoc]; rfl
  left_right := assocLaw_of_code G (codeG G) (codeB G s) (codeG G) (codeB G s) (codeB G s)
    (codeB G s) ((codeG G).cons (codeB G s)) ((codeB G s).snoc (codeG G))
    ((codeB G s).snoc (codeG G)) ((codeG G).cons (codeB G s)) (fun u v ↦ Fin.cons (u 0) v)
    (fun u v ↦ Fin.snoc u (v 0)) (fun u v ↦ Fin.snoc u (v 0)) (fun u v ↦ Fin.cons (u 0) v)
    (consMk G _ _) (snocMk G _ _) (snocMk G _ _) (consMk G _ _)
    (leftF s) (mlast (s + 1)) (mlast (s + 1)) (leftF s)
    (fun _ _ ↦ enc_codedHom _ _ _ _) (fun _ _ ↦ enc_codedHom _ _ _ _)
    (fun _ _ ↦ enc_codedHom _ _ _ _) (fun _ _ ↦ enc_codedHom _ _ _ _) fun a b c ↦ by
      rw [leftF_cons, leftF_cons, mlast_snoc, mlast_snoc]
      funext j
      cases j using Fin.lastCases with
      | last => simp only [Fin.snoc_last, mul_assoc]
      | cast j => simp only [Fin.snoc_castSucc, Fin.init]

theorem enc_bimodX_left (s n : ℕ) (x) :
    (codeB G s).enc (((bimodX G s).left).app n x) = leftF s (((codeG G).cons (codeB G s)).enc x) :=
  enc_codedHom _ _ _ _

theorem enc_bimodX_right (s n : ℕ) (x) :
    (codeB G s).enc (((bimodX G s).right).app n x) =
      mlast (s + 1) (((codeB G s).snoc (codeG G)).enc x) :=
  enc_codedHom _ _ _ _

/-- The right action of `A` on `A^{∘s} ∘ N` through `N`: multiply the last factor. -/
def rightT (s : ℕ) :
    (iterComposition (gSeq G) (gSeq G) s).composition (gSeq G) ⟶
      iterComposition (gSeq G) (gSeq G) s :=
  codedHom ((codeIter G s).snoc (codeG G)) (codeIter G s) (mlast s)

theorem rightT_zero :
    rightT G 0 = (CompMonoid.regularBimodule (gMon G)).right :=
  hom_ext_coded (codeG G) fun n x ↦ by
    induction x using Quot.ind with | mk x => ?_
    obtain ⟨⟨⟨k, js⟩, ρ⟩, c, d⟩ := x
    have hk : k = 1 := c.2
    subst hk
    funext j
    rfl

theorem rightT_succ (s : ℕ) :
    AssocLaw (P := gSeq G) (Q := iterComposition (gSeq G) (gSeq G) s) (𝟙 _) (rightT G (s + 1))
      (rightT G s) (𝟙 _) :=
  assocLaw_of_code G (codeG G) (codeIter G s) (codeG G) (codeIter G (s + 1)) (codeIter G s)
    (codeIter G (s + 1)) ((codeG G).cons (codeIter G s)) ((codeIter G (s + 1)).snoc (codeG G))
    ((codeIter G s).snoc (codeG G)) ((codeG G).cons (codeIter G s)) (fun u v ↦ Fin.cons (u 0) v)
    (fun u v ↦ Fin.snoc u (v 0)) (fun u v ↦ Fin.snoc u (v 0)) (fun u v ↦ Fin.cons (u 0) v)
    (consMk G _ _) (snocMk G _ _) (snocMk G _ _) (consMk G _ _)
    id (mlast (s + 1)) (mlast s) id (fun _ _ ↦ rfl) (fun _ _ ↦ enc_codedHom _ _ _ _)
    (fun _ _ ↦ enc_codedHom _ _ _ _) (fun _ _ ↦ rfl) fun a b c ↦ by
      change mlast (s + 1) (Fin.snoc (Fin.cons (a 0) b) (c 0)) =
        Fin.cons (a 0) (mlast s (Fin.snoc b (c 0)))
      rw [mlast_snoc, mlast_snoc]
      conv_lhs => rw [← Fin.snoc_init_self b, Fin.cons_snoc_eq_snoc_cons, Fin.init_snoc,
        Fin.snoc_last]
      rw [Fin.cons_snoc_eq_snoc_cons]

theorem left_spec (s : ℕ) :
    AssocLaw (R := iterComposition (gSeq G) (gSeq G) s)
      (CompMonoid.regularBimodule (gMon G)).left (𝟙 _) (𝟙 _)
      (compositionMap (𝟙 (gSeq G)) (barIso G s).inv ≫ (bimodX G s).left ≫ (barIso G s).hom) :=
  assocLaw_of_code G (codeG G) (codeG G) (codeIter G s) (codeG G) (codeM G s) (codeM G s)
    ((codeG G).cons (codeG G)) (codeM G s) (codeM G s) ((codeG G).cons (codeM G s))
    (fun u v ↦ Fin.cons (u 0) v) (fun u v ↦ Fin.cons (u 0) v) (fun u v ↦ Fin.cons (u 0) v)
    (fun u v ↦ Fin.cons (u 0) v)
    (consMk G _ _) (consMk G _ _) (consMk G _ _) (consMk G _ _)
    (fun x _ ↦ x 0 * x 1) id id
    (fun v ↦ df (s + 1) (leftF s (Fin.cons (v 0) (pp (s + 1) (Fin.tail v)))))
    (fun _ x ↦ enc_mul G x) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun n x ↦ by
      change (codeM G s).enc ((barIso G s).hom.app n ((bimodX G s).left.app n
        ((compositionMap (𝟙 (gSeq G)) (barIso G s).inv).app n x))) = _
      rw [enc_barIso_hom, enc_bimodX_left, enc_compositionMap_cons G (codeG G) (codeM G s)
        (codeG G) (codeB G s) (𝟙 _) (barIso G s).inv id (pp (s + 1)) (fun _ _ ↦ rfl)
        (fun _ _ ↦ enc_barIso_inv G _ _ _)]
      rfl) fun a b c ↦ by
      refine pp_injective (s + 1) ?_
      rw [pp_df]
      change pp (s + 1) (Fin.cons (a 0 * b 0) c) = fun j ↦ a 0 * pp (s + 1) (Fin.cons (b 0) c) j
      rw [pp_cons, pp_cons]
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact mul_assoc _ _ _

theorem right_spec (s : ℕ) :
    AssocLaw (P := gSeq G) (𝟙 _)
      (compositionMap (barIso G s).inv (𝟙 (gSeq G)) ≫ (bimodX G s).right ≫ (barIso G s).hom)
      (rightT G s) (𝟙 _) :=
  assocLaw_of_code G (codeG G) (codeIter G s) (codeG G) (codeM G s) (codeIter G s) (codeM G s)
    (codeM G s) ((codeM G s).snoc (codeG G)) ((codeIter G s).snoc (codeG G)) (codeM G s)
    (fun u v ↦ Fin.cons (u 0) v) (fun u v ↦ Fin.snoc u (v 0)) (fun u v ↦ Fin.snoc u (v 0))
    (fun u v ↦ Fin.cons (u 0) v) (consMk G _ _) (snocMk G _ _) (snocMk G _ _) (consMk G _ _)
    id (fun v ↦ df (s + 1) (mlast (s + 1) (Fin.snoc (pp (s + 1) (Fin.init v)) (v (Fin.last _)))))
    (mlast s) id (fun _ _ ↦ rfl) (fun n x ↦ by
      change (codeM G s).enc ((barIso G s).hom.app n ((bimodX G s).right.app n
        ((compositionMap (barIso G s).inv (𝟙 (gSeq G))).app n x))) = _
      rw [enc_barIso_hom, enc_bimodX_right, enc_compositionMap_snoc G (codeM G s) (codeG G)
        (codeB G s) (codeG G) (barIso G s).inv (𝟙 _) (pp (s + 1)) id
        (fun _ _ ↦ enc_barIso_inv G _ _ _) (fun _ _ ↦ rfl)]
      rfl) (fun _ _ ↦ enc_codedHom _ _ _ _) (fun _ _ ↦ rfl) fun a b c ↦ by
      refine pp_injective (s + 1) ?_
      rw [pp_df]
      change mlast (s + 1) (Fin.snoc (pp (s + 1) (Fin.init (Fin.snoc (α := fun _ ↦ G)
        (Fin.cons (α := fun _ ↦ G) (a 0) b) (c 0))))
        (Fin.snoc (α := fun _ ↦ G) (Fin.cons (α := fun _ ↦ G) (a 0) b) (c 0) (Fin.last _))) =
        pp (s + 1) (Fin.cons (α := fun _ ↦ G) (a 0) (mlast s (Fin.snoc b (c 0))))
      rw [Fin.init_snoc, Fin.snoc_last, mlast_snoc, mlast_snoc, Fin.cons_snoc_eq_snoc_cons,
        pp_snoc]
      conv_lhs => rw [← Fin.snoc_init_self b, Fin.cons_snoc_eq_snoc_cons, pp_snoc,
        Fin.init_snoc, Fin.snoc_last]
      rw [mul_assoc]

/-- The augmentation `ε : B_s → G`, `(y, z) ↦ z`. -/
def epsX : barX G ⟶ (SimplicialObject.const _).obj (gSeq G) where
  app Δ := ⟨fun n ↦ ⟨fun p ↦ (⟨p.1.2, p.2⟩ : {_g : G // n = 1}), continuous_of_discreteTopology⟩,
    fun _ _ ↦ rfl⟩
  naturality _ _ _ := rfl

/-- The bar resolution `B(G, G, G) → G` of `G` as an operad in arity `1`. -/
def barResolution : (gMon G).BarResolution where
  X := barX G
  iso := barIso G
  face s i := by
    rw [face_eq G s i]
    cases i using Fin.cases with
    | zero => exact assoc_face_zero G s
    | succ j => exact isBarFaceSucc_mface G s j
  degeneracy s i := by
    rw [degeneracy_eq G s i]
    cases i using Fin.cases with
    | zero => exact isUnitInsertion_mdeg G s
    | succ j => exact isBarDegeneracySucc_mdeg G s j
  bimod := bimodX G
  rightT := rightT G
  rightT_zero := rightT_zero G
  rightT_succ := rightT_succ G
  left_spec := left_spec G
  right_spec := right_spec G
  ε := epsX G
  ε_zero := hom_ext_coded (codeG G) fun _ _ ↦ rfl

end Bar

section Coefficients

variable (G) [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- The identity map of operads `G → G`, from the `∘`-monoid `G` to the operad `G`. -/
def gHom : (gMon G).OperadHom (gOp G) where
  toHom := 𝟙 _
  map_one := rfl
  map_mul _ _ _ := rfl

/-- The map of operads `G → H` induced by a group homomorphism `χ : G →* H`, from the `∘`-monoid
`G` to the operad `H`, both concentrated in arity `1`. -/
def gHomOf {H : Type} [Group H] [TopologicalSpace H] [DiscreteTopology H] (χ : G →* H) :
    (gMon G).OperadHom (gOp H) where
  toHom := ⟨fun _ ↦ ⟨fun x ↦ ⟨χ x.1, x.2⟩, continuous_of_discreteTopology⟩, fun _ _ ↦ rfl⟩
  map_one := Subtype.ext χ.map_one
  map_mul _ _ _ := Subtype.ext (χ.map_mul _ _)

/-- The group `ℤ`, written multiplicatively, with its discrete topology. -/
abbrev MZ : Type := Multiplicative ℤ

/-- The square-zero extension `G × ℤ → G` as an abelian group object in operads over `G`:
`(g, v){(h, w)} = (gh, v + w)`, fibrewise addition on the `ℤ` factor. -/
def zSys : (gOp G).CoefficientSystem where
  N := gOp (G × MZ)
  p := ⟨fun _ ↦ ⟨fun x ↦ ⟨x.1.1, x.2⟩, continuous_of_discreteTopology⟩, rfl, fun _ _ ↦ rfl,
    fun _ _ _ ↦ rfl⟩
  zero := ⟨fun _ ↦ ⟨fun x ↦ ⟨(x.1, 1), x.2⟩, continuous_of_discreteTopology⟩, rfl,
    fun _ _ ↦ rfl, fun _ _ _ ↦ Subtype.ext (Prod.ext rfl (mul_one 1).symm)⟩
  neg := ⟨fun _ ↦ ⟨fun x ↦ ⟨(x.1.1, x.1.2⁻¹), x.2⟩, continuous_of_discreteTopology⟩,
    Subtype.ext (Prod.ext rfl inv_one), fun _ _ ↦ rfl,
    fun _ _ _ ↦ Subtype.ext (Prod.ext rfl (mul_inv _ _))⟩
  add x y := ⟨(x.1.1, x.1.2 * y.1.2), x.2⟩
  p_zero _ _ := rfl
  p_neg _ _ := rfl
  p_add _ _ _ := rfl
  continuousOn_add _ := continuous_of_discreteTopology.continuousOn
  relabel_add _ _ _ _ := rfl
  comp_add _ _ _ _ _ _ _ := Subtype.ext (Prod.ext rfl (mul_mul_mul_comm _ _ _ _))
  add_assoc _ _ _ _ _ := Subtype.ext (Prod.ext rfl (mul_assoc _ _ _))
  add_comm x y h := Subtype.ext (Prod.ext (congrArg Subtype.val h) (mul_comm _ _))
  zero_add _ := Subtype.ext (Prod.ext rfl (one_mul _))
  neg_add_cancel _ := Subtype.ext (Prod.ext rfl (inv_mul_cancel _))

/-- The Hochschild cochain `g ↦ (g, t)` on the regular bimodule `G` (over `B = G`, `ε = id`),
valued in the square-zero extension: `t` is any point of the fibre `ℤ`. -/
def constCochain (t : MZ) :
    CompMonoid.HochschildCochain (CompMonoid.regularBimodule (gMon G)) (𝟙 _) (gHom G)
      (zSys G) where
  hom := ⟨fun n ↦ ⟨fun x ↦ (⟨(x.1, t), x.2⟩ : {_g : G × MZ // n = 1}),
    continuous_of_discreteTopology⟩, fun _ _ ↦ rfl⟩
  over _ _ := rfl
  left_hom _ _ _ := Subtype.ext (Prod.ext rfl (one_mul t).symm)
  right_hom _ _ _ := Subtype.ext (Prod.ext rfl (mul_one t).symm)

end Coefficients

section Complex

variable (G) [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- The Hochschild cochains on `B_s` with coefficients in `G × ℤ → G`. -/
abbrev Cochain (s : ℕ) : Type :=
  CompMonoid.HochschildCochain (bimodX G s) ((epsX G).app (op ⦋s⦌)) (gHom G) (zSys G)

/-- The fibre part `c(y, z) ∈ ℤ` of a cochain. -/
def fibre {s : ℕ} (g : Cochain G s) (p : (Fin (s + 1) → G) × G) : MZ :=
  (g.hom.app 1 ⟨p, rfl⟩).1.2

theorem cochain_hom_eq {s : ℕ} (g : Cochain G s) (n : ℕ) (x : ((barX G) _⦋s⦌).obj n) :
    g.hom.app n x = ⟨(x.1.2, fibre G g x.1), x.2⟩ := by
  have hn : n = 1 := x.2
  subst hn
  exact Subtype.ext (Prod.ext (congrArg Subtype.val (g.over 1 x)) rfl)

theorem cochain_ext {s : ℕ} {g h : Cochain G s} (H : ∀ p, fibre G g p = fibre G h p) : g = h :=
  CompMonoid.HochschildCochain.ext (SigmaObject.Hom.ext (funext fun n ↦ ContinuousMap.ext
    fun x ↦ by rw [cochain_hom_eq, cochain_hom_eq, H]))

theorem codeB_enc_castSucc (s : ℕ) {n : ℕ} (p : ((barX G) _⦋s⦌).obj n) (j : Fin (s + 1)) :
    (codeB G s).enc p j.castSucc = p.1.1 j :=
  Fin.snoc_castSucc (α := fun _ ↦ G) _ _ _

theorem codeB_enc_last (s : ℕ) {n : ℕ} (p : ((barX G) _⦋s⦌).obj n) :
    (codeB G s).enc p (Fin.last _) = p.1.2 :=
  Fin.snoc_last (α := fun _ ↦ G) _ _

/-- The left action on `B_s`: `a[y, z] = (ay, az)`. -/
theorem left_val (s : ℕ) (js : Fin 1 → ℕ) (a : (gSeq G).obj 1)
    (x : ∀ i, ((barX G) _⦋s⦌).obj (js i)) :
    ((bimodX G s).left.app _ (compositionMk js a x (.refl _))).1 =
      (fun j ↦ a.1 * (x 0).1.1 j, a.1 * (x 0).1.2) := by
  have h := enc_bimodX_left G s _ (compositionMk js a x (.refl _))
  rw [consMk G (codeG G) (codeB G s) js a x _ 0, leftF_cons] at h
  refine Prod.ext (funext fun j ↦ ?_) ?_
  · have h' := congrFun h j.castSucc
    simp only [codeB_enc_castSucc] at h'
    exact h'
  · have h' := congrFun h (Fin.last _)
    simp only [codeB_enc_last] at h'
    exact h'

/-- The right action on `B_s`: `[y, z]b = (y, zb)`. -/
theorem right_val (s : ℕ) (js : Fin 1 → ℕ) (x : ((barX G) _⦋s⦌).obj 1)
    (a : ∀ i, (gSeq G).obj (js i)) :
    ((bimodX G s).right.app _ (compositionMk js x a (.refl _))).1 = (x.1.1, x.1.2 * (a 0).1) := by
  have h := enc_bimodX_right G s _ (compositionMk js x a (.refl _))
  rw [snocMk G (codeB G s) (codeG G) js x a _ 0, mlast_snoc] at h
  refine Prod.ext (funext fun j ↦ ?_) ?_
  · have h' := congrFun h j.castSucc
    simp only [Fin.snoc_castSucc, Fin.init, codeB_enc_castSucc] at h'
    exact h'
  · have h' := congrFun h (Fin.last _)
    simp only [Fin.snoc_last, codeB_enc_last] at h'
    exact h'

theorem fibre_left {s : ℕ} (g : Cochain G s) (a : G) (y : Fin (s + 1) → G) (z : G) :
    fibre G g (fun j ↦ a * y j, a * z) = fibre G g (y, z) :=
  calc fibre G g (fun j ↦ a * y j, a * z)
      = (g.hom.app _ ((bimodX G s).left.app _ (compositionMk (fun _ : Fin 1 ↦ 1)
          (⟨a, rfl⟩ : (gSeq G).obj 1) (fun _ ↦ (⟨(y, z), rfl⟩ : ((barX G) _⦋s⦌).obj 1))
          (.refl _)))).1.2 := by
        rw [cochain_hom_eq G g]
        exact (congrArg (fibre G g) (left_val G s (fun _ ↦ 1) ⟨a, rfl⟩
          fun _ ↦ ⟨(y, z), rfl⟩)).symm
    _ = 1 * fibre G g (y, z) := by
        have h := g.left_hom (fun _ : Fin 1 ↦ 1) ⟨a, rfl⟩ fun _ ↦ ⟨(y, z), rfl⟩
        exact congrArg (fun w ↦ w.1.2) h
    _ = _ := one_mul _

theorem fibre_right {s : ℕ} (g : Cochain G s) (b : G) (y : Fin (s + 1) → G) (z : G) :
    fibre G g (y, z * b) = fibre G g (y, z) :=
  calc fibre G g (y, z * b)
      = (g.hom.app _ ((bimodX G s).right.app _ (compositionMk (fun _ : Fin 1 ↦ 1)
          (⟨(y, z), rfl⟩ : ((barX G) _⦋s⦌).obj 1) (fun _ ↦ (⟨b, rfl⟩ : (gSeq G).obj 1))
          (.refl _)))).1.2 := by
        rw [cochain_hom_eq G g]
        exact (congrArg (fibre G g) (right_val G s (fun _ ↦ 1) ⟨(y, z), rfl⟩
          fun _ ↦ ⟨b, rfl⟩)).symm
    _ = fibre G g (y, z) * 1 := by
        have h := g.right_hom (fun _ : Fin 1 ↦ 1) ⟨(y, z), rfl⟩ fun _ ↦ ⟨b, rfl⟩
        exact congrArg (fun w ↦ w.1.2) h
    _ = _ := mul_one _

/-- The cochain `(y, z) ↦ (z, c(y, z))` of an invariant fibre part `c`. -/
def cochainOfFn (s : ℕ) (c : (Fin (s + 1) → G) × G → MZ)
    (hl : ∀ a y z, c (fun j ↦ a * y j, a * z) = c (y, z))
    (hr : ∀ b y z, c (y, z * b) = c (y, z)) : Cochain G s where
  hom := ⟨fun n ↦ ⟨fun x ↦ (⟨(x.1.2, c x.1), x.2⟩ : {_g : G × MZ // n = 1}),
    continuous_of_discreteTopology⟩, fun _ _ ↦ rfl⟩
  over _ _ := rfl
  left_hom {k} js a x := by
    have hk : k = 1 := a.2
    subst hk
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact congrArg Prod.snd (left_val G s js a x)
    · show c ((bimodX G s).left.app _ (compositionMk js a x (.refl _))).1 = 1 * c (x 0).1
      rw [left_val, hl, one_mul]
  right_hom {k} js x a := by
    have hk : k = 1 := x.2
    subst hk
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact congrArg Prod.snd (right_val G s js x a)
    · show c ((bimodX G s).right.app _ (compositionMk js x a (.refl _))).1 = c x.1 * 1
      rw [right_val, hr, mul_one]

/-- The zero cochain: the zero section `(y, z) ↦ (z, 0)`. -/
instance (s : ℕ) : Zero (Cochain G s) :=
  ⟨cochainOfFn G s (fun _ ↦ 1) (fun _ _ _ ↦ rfl) fun _ _ _ ↦ rfl⟩

/-- The fibrewise sum of cochains. -/
instance (s : ℕ) : Add (Cochain G s) :=
  ⟨fun g h ↦ cochainOfFn G s (fun p ↦ fibre G g p * fibre G h p)
    (fun a y z ↦ by rw [fibre_left, fibre_left]) fun b y z ↦ by rw [fibre_right, fibre_right]⟩

/-- The fibrewise negative of a cochain. -/
instance (s : ℕ) : Neg (Cochain G s) :=
  ⟨fun g ↦ cochainOfFn G s (fun p ↦ (fibre G g p)⁻¹) (fun a y z ↦ by rw [fibre_left])
    fun b y z ↦ by rw [fibre_right]⟩

/-- The fibrewise abelian group of cochains on `B_s`. -/
instance (s : ℕ) : AddCommGroup (Cochain G s) where
  add_assoc _ _ _ := cochain_ext G fun _ ↦ mul_assoc _ _ _
  zero_add _ := cochain_ext G fun _ ↦ one_mul _
  add_zero _ := cochain_ext G fun _ ↦ mul_one _
  neg_add_cancel _ := cochain_ext G fun _ ↦ inv_mul_cancel _
  add_comm _ _ := cochain_ext G fun _ ↦ mul_comm _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Precomposition with the face/degeneracy operator `B(θ) : B_t → B_s`, `y ↦ y ∘ θ`. -/
def cochainMap {Δ Δ' : SimplexCategory} (θ : Δ ⟶ Δ') (g : Cochain G Δ.len) :
    Cochain G Δ'.len :=
  cochainOfFn G Δ'.len (fun p ↦ fibre G g (p.1 ∘ θ.toOrderHom, p.2))
    (fun a y z ↦ fibre_left G g a (y ∘ θ.toOrderHom) z)
    fun b y z ↦ fibre_right G g b (y ∘ θ.toOrderHom) z

/-- `cochainMap θ` as a map of abelian groups. -/
def cochainMapHom {Δ Δ' : SimplexCategory} (θ : Δ ⟶ Δ') :
    Cochain G Δ.len →+ Cochain G Δ'.len where
  toFun := cochainMap G θ
  map_zero' := cochain_ext G fun _ ↦ rfl
  map_add' _ _ := cochain_ext G fun _ ↦ rfl

/-- The cosimplicial abelian group `[s] ↦ Hom_{G-bimod/G}(B_s, G × ℤ)`. -/
def cochainObject : CosimplicialObject AddCommGrpCat.{0} where
  obj Δ := AddCommGrpCat.of (Cochain G Δ.len)
  map θ := AddCommGrpCat.ofHom (cochainMapHom G θ)
  map_id _ := AddCommGrpCat.ext fun _ ↦ cochain_ext G fun _ ↦ rfl
  map_comp _ _ := AddCommGrpCat.ext fun _ ↦ cochain_ext G fun _ ↦ rfl

/-- The Hochschild complex of `G` (as an operad in arity `1`) with coefficients in `G × ℤ → G`:
the homogeneous cochain complex of group cohomology `H^s(G; ℤ)`. -/
def hochschildComplex :
    (gMon G).HochschildComplex (barResolution G) (gHom G) (zSys G) where
  C := cochainObject G
  cochain _ := Equiv.refl _
  cochain_add s g h n x := by
    have hg := cochain_hom_eq G (s := s) g n x
    have hh := cochain_hom_eq G (s := s) h n x
    exact Subtype.ext (Prod.ext (congrArg (fun w ↦ w.1.1) hg).symm
      (congrArg₂ (· * ·) (congrArg (fun w ↦ w.1.2) hg) (congrArg (fun w ↦ w.1.2) hh)).symm)
  cochain_map {s _} θ g := SigmaObject.Hom.ext (funext fun n ↦ ContinuousMap.ext fun x ↦
    (cochain_hom_eq G (s := s) g n (((barX G).map θ.op).app n x)).symm)

end Complex

/-- The cyclic group `C₃ = ℤ/3`, written multiplicatively, discrete. -/
abbrev C3 : Type := Multiplicative (ZMod 3)

instance : TopologicalSpace C3 := ⊥

instance : DiscreteTopology C3 := ⟨rfl⟩

/-- The identity map of operads `C₃ → C₃`, `C₃` an operad concentrated in arity `1`
(Rezk §11.1, §23.4). -/
def operadHomC3 : (gMon C3).OperadHom (gOp C3) := gHom C3

/-- The cyclic group `C₆ = ℤ/6`, written multiplicatively, discrete. -/
abbrev C6 : Type := Multiplicative (ZMod 6)

instance : TopologicalSpace C6 := ⊥

instance : DiscreteTopology C6 := ⟨rfl⟩

/-- The inclusion `C₃ ↪ C₆`, `x ↦ 2x` in additive notation. -/
def incC3C6 : C3 →* C6 where
  toFun x := Multiplicative.ofAdd (2 * ((Multiplicative.toAdd x).val : ZMod 6))
  map_one' := rfl
  map_mul' := by decide

/-- `C₃ ↪ C₆` is injective and not the trivial map. -/
theorem incC3C6_injective : Function.Injective incC3C6 := by decide

/-- The inclusion `C₃ → C₆` as a map of operads concentrated in arity `1` (Rezk §11.1, §23.4):
not an identity, and injective (`incC3C6_injective`). -/
def opHomC3C6 : (gMon C3).OperadHom (gOp C6) := gHomOf C3 incC3C6

/-- The Hochschild cochain `g ↦ (g, 1)` of `C₃` (regular bimodule, `ε = id`) with coefficients in
the square-zero extension `C₃ × ℤ → C₃` (Rezk §23.4); `1 ∈ ℤ` is not the zero section. -/
def hcC3 :
    CompMonoid.HochschildCochain (CompMonoid.regularBimodule (gMon C3)) (𝟙 _) (gHom C3)
      (zSys C3) :=
  constCochain C3 (Multiplicative.ofAdd 1)

/-- The bar resolution `B(C₃, C₃, C₃) → C₃` of `C₃` as an operad in arity `1` (Rezk §23.4): the
classical two-sided bar construction, `B_s ≅ C₃^{s+2}`, augmented by the product. -/
def resC3 : (gMon C3).BarResolution := barResolution C3

/-- The bar construction `B(C₃, C₃, C₃)` of the regular `C₃`-bimodules (Rezk §23.4),
`B_s ≅ C₃ ∘ C₃^{∘s} ∘ C₃ ≅ C₃^{s+2}`. -/
def barC3 : BarConstruction (CompMonoid.regularBimodule (gMon C3))
    (CompMonoid.regularBimodule (gMon C3)) :=
  (barResolution C3).toBarConstruction

/-- The Hochschild cochain complex of `C₃` (an operad in arity `1`, Rezk §11.1) with coefficients
in the square-zero extension `C₃ × ℤ → C₃` (Rezk §23.4): `Cˢ` the `C₃`-invariant functions
`C₃^{s+2} → ℤ`, the homogeneous cochains of `H^s(C₃; ℤ)`.
-/
def hxC3 :
    (gMon C3).HochschildComplex resC3 operadHomC3 (zSys C3) :=
  hochschildComplex C3

end HT.Witnesses.AlgebraicTopology.Operad.Hochschild
