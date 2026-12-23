import Canon.InfinityCat.DifferentialGradedNerve.Nerve
import Canon.CategoryTheory.Enriched.DifferentialGraded.Sanity
import Mathlib.Tactic.Ring
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Quasicategory

/-!
# Tests for the simplices and faces of the differential graded nerve

Simplices are determined by, and can be given by, their values on strictly increasing chains.
Vertices are objects, edges are cycles of degree `0`, and a triangle is a homotopy from the
composite of two of its edges to the third. A tetrahedron fixes the signs of its equation, and in
every degree from `2` on the values are cycles once those in the lower positive degrees vanish.
-/

namespace InfinityCat

namespace DGNerveSanity

open CategoryTheory Simplicial Opposite EnrichedDGCategory

universe w v u

open DGNerve

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {n : ℕ}

/-- A chain with one interior entry. -/
theorem isChain_one {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) :
    IsChain i l (fun _ : Fin 1 => j) :=
  ⟨h.trans h', fun _ _ _ => le_rfl, fun _ => h, fun _ => h'⟩

/-- A chain without interior entries. -/
theorem isChain_zero {i j : Fin (n + 1)} (h : i ≤ j) (c : Fin 0 → Fin (n + 1)) : IsChain i j c :=
  ⟨h, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩

/-- Two simplices with the same vertices that agree on the strictly increasing chains are
equal. -/
theorem ext_of_strict {X : Fin (n + 1) → C} (x y : Simplex k C n) (hx : x.obj = X)
    (hy : y.obj = X)
    (h : ∀ m i j c (hc : IsStrictChain i j c), HEq (x.f m i j c hc.isChain)
      (y.f m i j c hc.isChain)) : x = y := by
  subst hx
  obtain ⟨X', g, g1, g2, g3, g4⟩ := y
  subst hy
  refine Simplex.ext_of_f rfl (heq_of_eq ?_)
  funext m i j c hc
  by_cases hs : IsStrictChain i j c
  · exact eq_of_heq (h m i j c hs)
  · cases m with
    | zero =>
      obtain rfl : i = j := hc.le.eq_or_lt.resolve_right fun hlt =>
        hs ⟨hlt, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
      exact (x.f_self i c hc).trans (g1 i c hc).symm
    | succ m => exact (x.f_eq_zero m i j c hc hs).trans (g2 m i j c hc hs).symm

/-- The value on a chain without interior entries depends on its two ends alone. -/
theorem f_congr_zero (x : Simplex k C n) (i j : Fin (n + 1)) (c c' : Fin 0 → Fin (n + 1))
    (h : IsChain i j c) (h' : IsChain i j c') : x.f 0 i j c h = x.f 0 i j c' h' := by
  obtain rfl : c = c' := funext fun a => a.elim0
  rfl

/-- On a triangle the value in degree `1` has as differential the composite of the two short
edges minus the long edge. -/
theorem triangle_d (x : Simplex k C n) (i j l : Fin (n + 1)) (h : i ≤ j) (h' : j ≤ l) :
    ((hom (k := k) (x.obj i) (x.obj l)).d 1 0).hom (x.f 1 i l (fun _ => j) (isChain_one h h')) =
      EnrichedDGCategory.comp (k := k) 0 0 0 rfl (x.f 0 j l Fin.elim0 (isChain_zero h' _))
          (x.f 0 i j Fin.elim0 (isChain_zero h _)) -
        x.f 0 i l Fin.elim0 (isChain_zero (h.trans h') _) := by
  refine (x.d_f_succ' 0 i l (fun _ => j) (isChain_one h h')).trans ?_
  rw [Fin.sum_univ_one, show ((0 + 1 - ((0 : Fin 1) : ℕ) : ℕ) : ℤ) = 1 from rfl,
    Int.negOnePow_one, Units.neg_smul, one_smul, neg_sub]
  exact congrArg₂ (· - ·) (congrArg₂
      (fun a b => EnrichedDGCategory.comp (k := k) 0 0 0 rfl a b)
      (f_congr_zero x j l _ _ _ _) (f_congr_zero x i j _ _ _ _))
    (f_congr_zero x i l _ _ _ _)

/-- A chain with two interior entries in the tetrahedron. -/
theorem isChain_tetrahedron : IsChain (0 : Fin 4) 3 ![1, 2] :=
  ⟨by decide, by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all, fun t => by fin_cases t <;> decide,
    fun t => by fin_cases t <;> decide⟩

/-- In a tetrahedron the value in degree `2` has as differential an alternating sum over the four
faces. The values of the two faces without an end of the chain are composed with the edge that they
leave out. -/
theorem tetrahedron_d (x : Simplex k C 3) :
    ((hom (k := k) (x.obj 0) (x.obj 3)).d 2 1).hom (x.f 2 0 3 ![1, 2] isChain_tetrahedron) =
      x.f 1 0 3 (fun _ => 2) (isChain_one (by decide) (by decide)) -
        x.f 1 0 3 (fun _ => 1) (isChain_one (by decide) (by decide)) +
        EnrichedDGCategory.comp (k := k) 0 1 1 rfl
          (x.f 0 2 3 Fin.elim0 (isChain_zero (by decide) _))
          (x.f 1 0 2 (fun _ => 1) (isChain_one (by decide) (by decide))) -
        EnrichedDGCategory.comp (k := k) 1 0 1 rfl
          (x.f 1 1 3 (fun _ => 2) (isChain_one (by decide) (by decide)))
          (x.f 0 0 1 Fin.elim0 (isChain_zero (by decide) _)) := by
  have e : ∀ (a b : Fin 4) (c c' : Fin 1 → Fin 4) (h : IsChain a b c) (h' : IsChain a b c'),
      c 0 = c' 0 → x.f 1 a b c h = x.f 1 a b c' h' := fun a b c c' h h' hc => by
    obtain rfl : c = c' := funext fun t => by rw [Subsingleton.elim t 0, hc]
    rfl
  refine (x.d_f_succ' 1 0 3 ![1, 2] isChain_tetrahedron).trans ?_
  rw [Fin.sum_univ_two, show ((1 + 1 - ((0 : Fin 2) : ℕ) : ℕ) : ℤ) = 2 from rfl,
    show ((1 + 1 - ((1 : Fin 2) : ℕ) : ℕ) : ℤ) = 1 from rfl, Int.negOnePow_one,
    Int.negOnePow_even 2 even_two, one_smul, Units.neg_smul, one_smul]
  have e1 := e 0 3 (![1, 2] ∘ (0 : Fin 2).succAbove) (fun _ => 2)
    (isChain_tetrahedron.delete 0) (isChain_one (by decide) (by decide)) rfl
  have e2 := e 0 3 (![1, 2] ∘ (1 : Fin 2).succAbove) (fun _ => 1)
    (isChain_tetrahedron.delete 1) (isChain_one (by decide) (by decide)) rfl
  have e3 := e 1 3 (upperPart ![1, 2] 0) (fun _ => 2)
    (isChain_tetrahedron.upper 0) (isChain_one (by decide) (by decide)) rfl
  have e4 := e 0 2 (lowerPart ![1, 2] 1) (fun _ => 1)
    (isChain_tetrahedron.lower 1) (isChain_one (by decide) (by decide)) rfl
  have e5 := f_congr_zero x 0 1 (lowerPart ![1, 2] 0) Fin.elim0
    (isChain_tetrahedron.lower 0) (isChain_zero (by decide) _)
  have e6 := f_congr_zero x 2 3 (upperPart ![1, 2] 1) Fin.elim0
    (isChain_tetrahedron.upper 1) (isChain_zero (by decide) _)
  rw [e1, e2]
  refine Eq.trans (congrArg₂ (fun a b => _ - a + -(_ - b))
    (congrArg₂ (fun a b => EnrichedDGCategory.comp (k := k) 1 0 1 rfl a b) e3 e5)
    (congrArg₂ (fun a b => EnrichedDGCategory.comp (k := k) 0 1 1 rfl a b) e6 e4)) ?_
  exact (show ∀ (A : Type v) [AddCommGroup A] (a b c d : A), a - b + -(c - d) = a - c + d - b from
    fun _ _ a b c d => by abel) _ _ _ _ _

/-- If the values of a simplex in the degrees `1, …, m` vanish, where `1 ≤ m`, then its values in
degree `m + 1` are cycles. -/
theorem d_f_eq_zero (x : Simplex k C n) {m : ℕ} (hm : 1 ≤ m)
    (hx : ∀ l, 1 ≤ l → l ≤ m → ∀ i j c h, x.f l i j c h = 0) (i j : Fin (n + 1))
    (c : Fin (m + 1) → Fin (n + 1)) (h : IsChain i j c) :
    ((hom (k := k) (x.obj i) (x.obj j)).d ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom (x.f (m + 1) i j c h) =
      0 := by
  rw [x.d_f_succ' m i j c h]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [hx m hm le_rfl]
  rcases Nat.eq_zero_or_pos (t : ℕ) with ht | ht
  · rw [hx (m - t) (by omega) (by omega), map_zero, LinearMap.zero_apply, sub_zero, smul_zero]
  · rw [hx t ht (by omega), map_zero, sub_zero, smul_zero]

open Classical in
/-- The value on every chain of a family given on strictly increasing chains: the family there,
the identity on a chain `i, i`, zero otherwise. -/
noncomputable def extend (X : Fin (n + 1) → C)
    (g : ∀ (m : ℕ) (i j : Fin (n + 1)) (c : Fin m → Fin (n + 1)), IsStrictChain i j c →
      (hom (k := k) (X i) (X j)).X (m : ℤ)) :
    ∀ (m : ℕ) (i j : Fin (n + 1)) (c : Fin m → Fin (n + 1)), IsChain i j c →
      (hom (k := k) (X i) (X j)).X (m : ℤ) :=
  fun m i j c _ =>
    if h : IsStrictChain i j c then g m i j c h
    else if h0 : m = 0 ∧ i = j then h0.1 ▸ h0.2 ▸ EnrichedDGCategory.id (k := k) (X i)
    else 0

/-- A family on the strictly increasing chains that satisfies the equations of the differential
graded nerve is that of a simplex, so a simplex is such a family and nothing more. -/
theorem exists_simplex (X : Fin (n + 1) → C)
    (g : ∀ (m : ℕ) (i j : Fin (n + 1)) (c : Fin m → Fin (n + 1)), IsStrictChain i j c →
      (hom (k := k) (X i) (X j)).X (m : ℤ))
    (h0 : ∀ i j c h, ((hom (k := k) (X i) (X j)).d ((0 : ℕ) : ℤ) (-1)).hom (g 0 i j c h) = 0)
    (h1 : ∀ (m : ℕ) (i j : Fin (n + 1)) (c : Fin (m + 1) → Fin (n + 1))
      (h : IsStrictChain i j c),
      ((hom (k := k) (X i) (X j)).d ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom (g (m + 1) i j c h) =
        ∑ t : Fin (m + 1), ((m + 1 - t : ℕ) : ℤ).negOnePow •
          (extend X g m i j (c ∘ t.succAbove) (h.isChain.delete t) -
            EnrichedDGCategory.comp (k := k) ((m - t : ℕ) : ℤ) ((t : ℕ) : ℤ) (m : ℤ) (by omega)
              (extend X g (m - t) (c t) j (upperPart c t) (h.isChain.upper t))
              (extend X g t i (c t) (lowerPart c t) (h.isChain.lower t)))) :
    ∃ x : Simplex k C n, x.obj = X ∧
      ∀ m i j c (h : IsStrictChain i j c), HEq (x.f m i j c h.isChain) (g m i j c h) := by
  classical
  have hg : ∀ m i j c hc (h : IsStrictChain i j c), extend X g m i j c hc = g m i j c h :=
    fun m i j c hc h => dif_pos h
  refine ⟨⟨X, extend X g, fun i c hc => ?_, fun m i j c hc hn => ?_,
    fun i j c hc hs => ?_, fun m i j c hc hs => ?_⟩, rfl,
      fun m i j c h => heq_of_eq (hg m i j c h.isChain h)⟩
  · rw [extend, dif_neg fun hh => lt_irrefl i hh.lt, dif_pos ⟨rfl, rfl⟩]
  · rw [extend, dif_neg hn, dif_neg (by omega)]
  · rw [hg 0 i j c hc hs]
    exact h0 i j c hs
  · rw [hg (m + 1) i j c hc hs]
    exact h1 m i j c hs

/-- The restriction along a monotone map only reads off values. -/
theorem map_f {l : ℕ} (x : Simplex k C n) (α : Fin (l + 1) →o Fin (n + 1)) (m : ℕ)
    (i j : Fin (l + 1)) (c : Fin m → Fin (l + 1)) (h : IsChain i j c) :
    (x.map α).f m i j c h = x.f m (α i) (α j) (α ∘ c) (h.map α) :=
  rfl

/-- A degenerate edge is the identity. -/
theorem degenerate_edge (x : (dgNerve k C) _⦋0⦌) :
    DGNerve.Simplex.f ((dgNerve k C).σ 0 x) 0 0 1 Fin.elim0 (isChain_zero (Fin.zero_le 1) _) =
      EnrichedDGCategory.id (k := k) (DGNerve.Simplex.obj x 0) :=
  DGNerve.Simplex.f_self (n := 0) x 0 _ _

variable (k C) in
/-- The vertices are the objects of `C`. -/
theorem obj_zero_bijective :
    Function.Bijective fun x : (dgNerve k C) _⦋0⦌ => DGNerve.Simplex.obj x 0 := by
  refine ⟨fun x y h => ?_, fun X => ?_⟩
  · refine ext_of_strict (X := (x : Simplex k C 0).obj) x y rfl ?_ fun m i j c hc => ?_
    · funext i
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      exact h.symm
    · exact absurd hc.lt (Subsingleton.elim (α := Fin 1) i j).not_lt
  · have no : ∀ {m : ℕ} {i j : Fin 1} {c : Fin m → Fin 1}, ¬ IsStrictChain i j c := fun h =>
      h.lt.ne (Subsingleton.elim (α := Fin 1) _ _)
    obtain ⟨x, hx, -⟩ := exists_simplex (k := k) (n := 0) (fun _ => X)
      (fun _ _ _ _ h => (no h).elim) (fun _ _ _ h => (no h).elim) (fun _ _ _ _ h => (no h).elim)
    exact ⟨x, congrFun hx 0⟩

/-- Every cycle of degree `0` is an edge, and an edge is determined by it. -/
theorem existsUnique_edge {X Y : C} (g : ZeroCycles.mk (k := k) X ⟶ .mk Y) :
    ∃! x : (dgNerve k C) _⦋1⦌, ∃ (hX : DGNerve.Simplex.obj x 0 = X)
      (hY : DGNerve.Simplex.obj x 1 = Y),
      DGNerve.Simplex.f x 0 0 1 Fin.elim0 (isChain_zero (Fin.zero_le 1) _) = hX ▸ hY ▸ g.1 := by
  have key : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1 := by decide
  have low : ∀ {m : ℕ} {i j : Fin 2} {c : Fin m → Fin 2}, IsStrictChain i j c → m = 0 := by
    intro m i j c h
    by_contra hm
    have h1 := key _ _ (h.left_lt ⟨0, by omega⟩)
    have h2 := key _ _ (h.lt_right ⟨0, by omega⟩)
    exact absurd (h1.2.symm.trans h2.1) (by decide)
  obtain ⟨x₀, hx₀, hf₀⟩ := exists_simplex (k := k) (n := 1) ![X, Y]
    (fun m i j c h => by
      have hi := (key i j h.lt).1
      have hj := (key i j h.lt).2
      have hm := low h
      subst hi hj hm
      exact g.1)
    (fun i j c h => by
      obtain ⟨rfl, rfl⟩ := key i j h.lt
      exact LinearMap.mem_ker.1 g.2)
    (fun m i j c h => absurd (low h) (Nat.succ_ne_zero _))
  obtain ⟨X', f, f1, f2, f3, f4⟩ := x₀
  subst hx₀
  refine ⟨⟨_, f, f1, f2, f3, f4⟩, ⟨rfl, rfl, eq_of_heq (hf₀ 0 0 1 Fin.elim0
    ⟨by decide, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩)⟩, fun y hy => ?_⟩
  obtain ⟨hX, hY, hf⟩ := hy
  subst hX hY
  have hobj : (y : Simplex k C 1).obj = ![Simplex.obj y 0, Simplex.obj y 1] := by
    funext (i : Fin 2)
    fin_cases i <;> rfl
  refine ext_of_strict (X := (y : Simplex k C 1).obj) y _ rfl hobj.symm fun m i j c hc => ?_
  obtain ⟨rfl, rfl⟩ := key i j hc.lt
  obtain rfl := low hc
  obtain rfl : c = Fin.elim0 := funext fun a => a.elim0
  exact (heq_of_eq hf).trans (hf₀ 0 0 1 _ hc).symm

section Example

open scoped DifferentialGradedSanity

/-- In the differential graded category of Laurent polynomials over `ℤ` there is a triangle with
short edges `2` and `3` and long edge `5`; its value in degree `1` is `1 = 2 * 3 - 5`, so it does
not come from a composable pair of cycles. -/
theorem exists_laurent_triangle :
    ∃ x : Simplex ℤ Unit 2,
      x.f 0 0 1 Fin.elim0 (isChain_zero (by decide) _) = (2 : ℤ) ∧
      x.f 0 1 2 Fin.elim0 (isChain_zero (by decide) _) = (3 : ℤ) ∧
      x.f 0 0 2 Fin.elim0 (isChain_zero (by decide) _) = (5 : ℤ) ∧
      x.f 1 0 2 (fun _ => 1) (isChain_one (by decide) (by decide)) = (1 : ℤ) := by
  classical
  let g : ∀ (m : ℕ) (i j : Fin 3) (c : Fin m → Fin 3), IsStrictChain i j c →
      (hom (k := ℤ) () ()).X (m : ℤ) := fun m i j _ _ =>
    if m = 1 then (1 : ℤ) else if i = 0 ∧ j = 1 then (2 : ℤ) else
      if i = 1 then (3 : ℤ) else (5 : ℤ)
  obtain ⟨⟨X, f, f1, f2, f3, f4⟩, hX, hf⟩ := exists_simplex (fun _ => ()) g
    (fun i j c h => by rfl) (fun m i j c h => by
      obtain ⟨hi, hj, hm, hc⟩ : i = 0 ∧ j = 2 ∧ m = 0 ∧ c 0 = 1 := by
        have h1 := Fin.lt_def.1 (h.left_lt 0)
        have h2 := Fin.lt_def.1 (h.lt_right 0)
        have h3 := j.isLt
        refine ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega), ?_, Fin.ext (by simp; omega)⟩
        by_contra hm
        have h4 := Fin.lt_def.1 (h.strictMono
          (show (0 : Fin (m + 1)) < Fin.last m from Fin.lt_def.2 (by simp; omega)))
        have h5 := Fin.lt_def.1 (h.lt_right (Fin.last m))
        omega
      subst hi hj hm
      obtain rfl : c = fun _ => 1 := funext fun t => by rw [show t = 0 from Fin.fin_one_eq_zero t, hc]
      rw [Fin.sum_univ_one]
      have e : ∀ (a b : Fin 3) (e : Fin 0 → Fin 3) (he : IsChain a b e) (hab : a < b),
          extend (fun _ => ()) g 0 a b e he =
            if a = 0 ∧ b = 1 then (2 : ℤ) else if a = 1 then (3 : ℤ) else (5 : ℤ) :=
        fun a b e he hab => dif_pos (⟨hab, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩ :
          IsStrictChain a b e)
      show (1 : ℤ) = _
      rw [e 0 2 _ _ (by decide)]
      change (1 : ℤ) = ((1 : ℕ) : ℤ).negOnePow • ((5 : ℤ) -
        LinearMap.mul ℤ ℤ (extend (fun _ => ()) g 0 1 2 _ _) (extend (fun _ => ()) g 0 0 1 _ _))
      rw [e 1 2 _ _ (by decide), e 0 1 _ _ (by decide)]
      rfl)
  subst hX
  exact ⟨⟨_, f, f1, f2, f3, f4⟩,
    eq_of_heq (hf 0 0 1 _ ⟨by decide, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩),
    eq_of_heq (hf 0 1 2 _ ⟨by decide, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩),
    eq_of_heq (hf 0 0 2 _ ⟨by decide, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩),
    eq_of_heq (hf 1 0 2 _ ⟨by decide, fun a b hab => absurd hab
      (Subsingleton.elim a b).not_lt, fun _ => by decide, fun _ => by decide⟩)⟩

/-- The complex of `ℤ[t, t⁻¹] ⊕ ℤ[t, t⁻¹] e`, `e` of degree `1`: in degree `n` the pairs of the
coefficients of `t ^ n` and `t ^ (n - 1) e`, with `d t = 1` and `d e = 0`. -/
@[reducible] noncomputable def signComplex : ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ (ℤ × ℤ)
  d i j := if j + 1 = i then ModuleCat.ofHom
    (if i % 2 = 1 then LinearMap.inl ℤ ℤ ℤ ∘ₗ LinearMap.fst ℤ ℤ ℤ
      else LinearMap.inr ℤ ℤ ℤ ∘ₗ LinearMap.snd ℤ ℤ ℤ) else 0
  shape i j h := if_neg h
  d_comp_d' i j l hij hjl := by
    simp only [ComplexShape.down_Rel] at hij hjl
    rw [if_pos hij, if_pos hjl]
    split_ifs <;> first | omega | (refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_); simp)

/-- The product of `ℤ[t, t⁻¹] ⊕ ℤ[t, t⁻¹] e` with a right factor of degree `q`: `e e = 0` and
`e t = -t e`. -/
@[reducible] def signMul (q : ℤ) : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ →ₗ[ℤ] ℤ × ℤ :=
  LinearMap.mk₂ ℤ (fun g f => (g.1 * f.1, g.1 * f.2 + (q.negOnePow : ℤ) * g.2 * f.1))
    (fun g g' f => by ext <;> simp <;> ring) (fun a g f => by ext <;> simp <;> ring)
    (fun g f f' => by ext <;> simp <;> ring) (fun a g f => by ext <;> simp <;> ring)

/-- The one object of the differential graded category of that algebra. -/
inductive SignObj : Type where
  | point : SignObj

/-- There is only the one object. -/
instance : Subsingleton SignObj :=
  ⟨fun a b => by cases a; cases b; rfl⟩

/-- The differential graded category with one object of that algebra. -/
@[reducible] noncomputable def signDG : EnrichedDGCategory.{0} ℤ SignObj where
  hom _ _ := signComplex
  comp _ q _ _ := signMul q
  id _ := ((1 : ℤ), (0 : ℤ))
  leibniz p q n p' q' n' h hp hq hn g f := by
    obtain rfl : n = p + q := h.symm
    obtain rfl : q' = q - 1 := by omega
    dsimp only [signComplex]
    rcases Int.emod_two_eq_zero_or_one p with hp2 | hp2 <;>
      rcases Int.emod_two_eq_zero_or_one q with hq2 | hq2 <;>
      (first
        | rw [Int.negOnePow_even p (Int.even_iff.2 hp2)]
        | rw [Int.negOnePow_odd p (Int.odd_iff.2 hp2)]) <;>
      split_ifs <;> first
        | omega
        | (refine Prod.ext ?_ ?_ <;>
            simp [signMul, Int.negOnePow_sub, Int.negOnePow_one,
              Int.negOnePow_even q, Int.negOnePow_odd q, Int.even_iff, Int.odd_iff, hq2] <;> ring)
  id_comp q f := by ext <;> simp [signMul]
  comp_id p g := by ext <;> simp [signMul]
  assoc p q r pq qr n h₁ h₂ h₃ h₄ h g f := by
    subst h₃
    ext <;> simp [signMul, Int.negOnePow_add] <;> ring

attribute [local instance] signDG

/-- In a tetrahedron with the value `t e` in degree `2` the face opposite to the first interior
vertex carries `e`, not `-e`: its sign is counted from the top of the chain. -/
theorem exists_sign_tetrahedron :
    ∃ x : Simplex ℤ SignObj 3,
      x.f 2 0 3 ![1, 2] isChain_tetrahedron = ((0 : ℤ), (1 : ℤ)) ∧
      x.f 1 0 3 (fun _ => 2) (isChain_one (by decide) (by decide)) = ((0 : ℤ), (1 : ℤ)) ∧
      x.f 1 0 3 (fun _ => 1) (isChain_one (by decide) (by decide)) = 0 ∧
      x.f 1 0 2 (fun _ => 1) (isChain_one (by decide) (by decide)) = 0 ∧
      x.f 1 1 3 (fun _ => 2) (isChain_one (by decide) (by decide)) = 0 := by
  classical
  let g : ∀ (m : ℕ) (i j : Fin 4) (c : Fin m → Fin 4), IsStrictChain i j c →
      (hom (k := ℤ) SignObj.point SignObj.point).X (m : ℤ) := fun m i j c _ =>
    if h : m = 1 then
      (if i = 0 ∧ j = 3 ∧ c ⟨0, by omega⟩ = 2 then ((0 : ℤ), (1 : ℤ)) else ((0 : ℤ), (0 : ℤ)))
    else if m = 0 then ((1 : ℤ), (0 : ℤ)) else ((0 : ℤ), (1 : ℤ))
  obtain ⟨⟨X, f, f1, f2, f3, f4⟩, hX, hf⟩ := exists_simplex (fun _ => SignObj.point) g
    (fun i j c h => by
      show (signComplex.d ((0 : ℕ) : ℤ) (-1)).hom (g 0 i j c h) = 0
      simp [g, signComplex]) (fun m i j c h => by
    match m, c, h with
    | 0, c, h =>
      rw [Fin.sum_univ_one]
      have e : ∀ (l : ℕ) (a b : Fin 4) (e : Fin l → Fin 4) (he : IsChain a b e), l = 0 →
          a < b → extend (fun _ => SignObj.point) g l a b e he = ((1 : ℤ), (0 : ℤ)) := by
        rintro l a b e he rfl hab
        exact dif_pos (⟨hab, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩ :
          IsStrictChain a b e)
      rw [e 0 i j _ _ rfl h.lt, e _ (c 0) j (upperPart c 0) _ (Nat.zero_sub _) (h.lt_right 0),
        e _ i (c 0) (lowerPart c 0) _ rfl (h.left_lt 0)]
      show (signComplex.d ((0 + 1 : ℕ) : ℤ) ((0 : ℕ) : ℤ)).hom (g 1 i j c h) = _
      simp only [g, signComplex]
      change _ = (((0 + 1 - ((0 : Fin 1) : ℕ) : ℕ) : ℤ).negOnePow •
        (((1 : ℤ), (0 : ℤ)) - signMul _ ((1 : ℤ), (0 : ℤ)) ((1 : ℤ), (0 : ℤ))) : ℤ × ℤ)
      split_ifs <;> first | omega | simp [signMul]
    | 1, c, h =>
      have h1 := Fin.lt_def.1 (h.left_lt 0)
      have h2 := Fin.lt_def.1 (h.strictMono (show (0 : Fin 2) < 1 by decide))
      have h3 := Fin.lt_def.1 (h.lt_right 1)
      have h4 := j.isLt
      obtain rfl : i = 0 := Fin.ext (by simp; omega)
      obtain rfl : j = 3 := Fin.ext (by simp; omega)
      obtain rfl : c = ![1, 2] := funext fun t => by
        fin_cases t <;> apply Fin.ext <;> simp <;> omega
      have e0 : ∀ (l : ℕ) (a b : Fin 4) (e : Fin l → Fin 4) (he : IsChain a b e), l = 0 →
          a < b → extend (fun _ => SignObj.point) g l a b e he = ((1 : ℤ), (0 : ℤ)) := by
        rintro l a b e he rfl hab
        exact dif_pos (⟨hab, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩ :
          IsStrictChain a b e)
      have e1 : ∀ (l : ℕ) (a b : Fin 4) (e : Fin l → Fin 4) (he : IsChain a b e) (hl : l = 1),
          a < e ⟨0, by omega⟩ → e ⟨0, by omega⟩ < b →
          extend (fun _ => SignObj.point) g l a b e he =
            (if a = 0 ∧ b = 3 ∧ e ⟨0, by omega⟩ = 2 then ((0 : ℤ), (1 : ℤ))
              else ((0 : ℤ), (0 : ℤ))) := by
        rintro l a b e he rfl hab hb
        exact dif_pos (⟨hab.trans hb, fun x y hxy => absurd hxy (Subsingleton.elim x y).not_lt,
          fun x => by rw [Subsingleton.elim x 0]; exact hab,
          fun x => by rw [Subsingleton.elim x 0]; exact hb⟩ : IsStrictChain a b e)
      rw [Fin.sum_univ_two, e1 1 0 3 _ _ rfl (by decide) (by decide),
        e1 1 0 3 _ _ rfl (by decide) (by decide),
        e1 _ _ 3 (upperPart ![(1 : Fin 4), 2] 0) _ (by decide) (by decide) (by decide),
        e0 _ 0 _ (lowerPart ![(1 : Fin 4), 2] 0) _ (by decide) (by decide),
        e0 _ _ 3 (upperPart ![(1 : Fin 4), 2] 1) _ (by decide) (by decide),
        e1 _ 0 _ (lowerPart ![(1 : Fin 4), 2] 1) _ (by decide) (by decide) (by decide)]
      show (signComplex.d ((1 + 1 : ℕ) : ℤ) ((1 : ℕ) : ℤ)).hom (g 2 0 3 ![1, 2] h) = _
      simp [g, signComplex, upperPart, lowerPart]
      decide
    | m + 2, c, h =>
      have h1 := Fin.lt_def.1 (h.left_lt 0)
      have h2 := Fin.lt_def.1 (h.strictMono (show (0 : Fin (m + 3)) < 1 from Fin.zero_lt_one))
      have h3 := Fin.lt_def.1 (h.strictMono (show (1 : Fin (m + 3)) < ⟨2, by omega⟩ from
        Fin.lt_def.2 (by simp)))
      have h4 := Fin.lt_def.1 (h.lt_right ⟨2, by omega⟩)
      have h5 := j.isLt
      omega)
  subst hX
  have hs1 : ∀ {a b l : Fin 4}, a < b → b < l → IsStrictChain a l (fun _ : Fin 1 => b) :=
    fun hab hbl => ⟨hab.trans hbl, fun x y hxy => absurd hxy (Subsingleton.elim x y).not_lt,
      fun _ => hab, fun _ => hbl⟩
  have hs2 : IsStrictChain (0 : Fin 4) 3 ![1, 2] :=
    ⟨by decide, by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all,
      fun t => by fin_cases t <;> decide, fun t => by fin_cases t <;> decide⟩
  exact ⟨⟨_, f, f1, f2, f3, f4⟩, eq_of_heq (hf 2 0 3 _ hs2),
    eq_of_heq (hf 1 0 3 _ (hs1 (by decide) (by decide))),
    eq_of_heq (hf 1 0 3 _ (hs1 (by decide) (by decide))),
    eq_of_heq (hf 1 0 2 _ (hs1 (by decide) (by decide))),
    eq_of_heq (hf 1 1 3 _ (hs1 (by decide) (by decide)))⟩

/-- Unlike the nerve of a category, the differential graded nerve has triangles that differ
although their three edges agree. -/
theorem exists_triangles_same_faces :
    ∃ x y : (dgNerve ℤ SignObj) _⦋2⦌,
      x ≠ y ∧ ∀ i, (dgNerve ℤ SignObj).δ i x = (dgNerve ℤ SignObj).δ i y := by
  classical
  have key : ∀ (z : ℤ × ℤ), z.1 = 0 → ∃ x : Simplex ℤ SignObj 2,
      (∀ i j, i < j → ∀ c h, x.f 0 i j c h = ((1 : ℤ), (0 : ℤ))) ∧
      x.f 1 0 2 (fun _ => 1) (isChain_one (by decide) (by decide)) = z := by
    intro z hz
    let g : ∀ (m : ℕ) (i j : Fin 3) (c : Fin m → Fin 3), IsStrictChain i j c →
        (hom (k := ℤ) SignObj.point SignObj.point).X (m : ℤ) := fun m _ _ _ _ =>
      if m = 0 then ((1 : ℤ), (0 : ℤ)) else z
    obtain ⟨⟨X, f, f1, f2, f3, f4⟩, hX, hf⟩ := exists_simplex (fun _ => SignObj.point) g
      (fun i j c h => by
        show (signComplex.d ((0 : ℕ) : ℤ) (-1)).hom (g 0 i j c h) = 0
        simp [g, signComplex]) (fun m i j c h => by
        match m, c, h with
        | 0, c, h =>
          rw [Fin.sum_univ_one]
          have e : ∀ (l : ℕ) (a b : Fin 3) (e : Fin l → Fin 3) (he : IsChain a b e), l = 0 →
              a < b → extend (fun _ => SignObj.point) g l a b e he = ((1 : ℤ), (0 : ℤ)) := by
            rintro l a b e he rfl hab
            exact dif_pos (⟨hab, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩ :
              IsStrictChain a b e)
          rw [e 0 i j _ _ rfl h.lt, e _ (c 0) j (upperPart c 0) _ (Nat.zero_sub _) (h.lt_right 0),
            e _ i (c 0) (lowerPart c 0) _ rfl (h.left_lt 0)]
          show (signComplex.d ((0 + 1 : ℕ) : ℤ) ((0 : ℕ) : ℤ)).hom (g 1 i j c h) = _
          simp only [g, signComplex]
          change _ = (((0 + 1 - ((0 : Fin 1) : ℕ) : ℕ) : ℤ).negOnePow •
            (((1 : ℤ), (0 : ℤ)) - signMul _ ((1 : ℤ), (0 : ℤ)) ((1 : ℤ), (0 : ℤ))) : ℤ × ℤ)
          simp [signMul, hz]
        | m + 1, c, h =>
          have h1 := Fin.lt_def.1 (h.left_lt 0)
          have h2 := Fin.lt_def.1 (h.strictMono
            (show (0 : Fin (m + 2)) < 1 from Fin.zero_lt_one))
          have h3 := Fin.lt_def.1 (h.lt_right 1)
          have h4 := j.isLt
          omega)
    subst hX
    exact ⟨⟨_, f, f1, f2, f3, f4⟩, fun i j hij c h => (eq_of_heq (hf 0 i j c
        ⟨hij, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩)).trans (if_pos rfl),
      (eq_of_heq (hf 1 0 2 _ ⟨by decide, fun a b hab => absurd hab
        (Subsingleton.elim a b).not_lt, fun _ => by decide, fun _ => by decide⟩)).trans
          (if_neg one_ne_zero)⟩
  obtain ⟨x, hx, hx'⟩ := key ((0 : ℤ), (0 : ℤ)) rfl
  obtain ⟨y, hy, hy'⟩ := key ((0 : ℤ), (1 : ℤ)) rfl
  refine ⟨x, y, fun h => ?_, fun l => ?_⟩
  · subst h
    exact absurd (congrArg Prod.snd (hx'.symm.trans hy')) (by decide)
  · refine ext_of_strict (X := fun _ => SignObj.point) _ _ (funext fun _ => Subsingleton.elim _ _)
      (funext fun _ => Subsingleton.elim _ _) fun m i j c hc => ?_
    have h1 : (i : ℕ) < j := hc.lt
    have h2 := j.isLt
    obtain rfl : m = 0 := by
      by_contra hm
      have h3 : (i : ℕ) < c ⟨0, by omega⟩ := hc.left_lt _
      have h4 : (c ⟨0, by omega⟩ : ℕ) < j := hc.lt_right _
      simp at h2
      omega
    exact heq_of_eq ((hx _ _ (Fin.strictMono_succAbove l hc.lt) _ _).trans
      (hy _ _ (Fin.strictMono_succAbove l hc.lt) _ _).symm)

/-- The faces of a triangle omit the vertex of the same number: the face `0` of a triangle with
short edges `2` and `3` is the edge `3`. -/
theorem exists_triangle_face_zero :
    ∃ x : (dgNerve ℤ SignObj) _⦋2⦌,
      Simplex.f x 0 0 1 Fin.elim0 (isChain_zero (Fin.zero_le 1) _) = ((2 : ℤ), (0 : ℤ)) ∧
      Simplex.f ((dgNerve ℤ SignObj).δ 0 x) 0 0 1 Fin.elim0 (isChain_zero (Fin.zero_le 1) _) =
        ((3 : ℤ), (0 : ℤ)) := by
  classical
  let g : ∀ (m : ℕ) (i j : Fin 3) (c : Fin m → Fin 3), IsStrictChain i j c →
      (hom (k := ℤ) SignObj.point SignObj.point).X (m : ℤ) := fun m i j _ _ =>
    if m = 0 then
      (if i = 0 ∧ j = 1 then ((2 : ℤ), (0 : ℤ)) else
        if i = 1 then ((3 : ℤ), (0 : ℤ)) else ((6 : ℤ), (0 : ℤ)))
    else ((0 : ℤ), (0 : ℤ))
  obtain ⟨⟨X, f, f1, f2, f3, f4⟩, hX, hf⟩ := exists_simplex (fun _ => SignObj.point) g
    (fun i j c h => by
      show (signComplex.d ((0 : ℕ) : ℤ) (-1)).hom (g 0 i j c h) = 0
      simp only [g, signComplex]
      split_ifs <;> first | omega | simp) (fun m i j c h => by
      obtain ⟨hi, hj, hm, hc⟩ : i = 0 ∧ j = 2 ∧ m = 0 ∧ c 0 = 1 := by
        have h1 := Fin.lt_def.1 (h.left_lt 0)
        have h2 := Fin.lt_def.1 (h.lt_right 0)
        have h3 := j.isLt
        refine ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega), ?_, Fin.ext (by simp; omega)⟩
        by_contra hm
        have h4 := Fin.lt_def.1 (h.strictMono
          (show (0 : Fin (m + 1)) < Fin.last m from Fin.lt_def.2 (by simp; omega)))
        have h5 := Fin.lt_def.1 (h.lt_right (Fin.last m))
        omega
      subst hi hj hm
      obtain rfl : c = fun _ => 1 := funext fun t => by
        rw [show t = 0 from Fin.fin_one_eq_zero t, hc]
      rw [Fin.sum_univ_one]
      have e : ∀ (l : ℕ) (a b : Fin 3) (e : Fin l → Fin 3) (he : IsChain a b e), l = 0 → a < b →
          extend (fun _ => SignObj.point) g l a b e he =
            if a = 0 ∧ b = 1 then ((2 : ℤ), (0 : ℤ)) else
              if a = 1 then ((3 : ℤ), (0 : ℤ)) else ((6 : ℤ), (0 : ℤ)) := by
        rintro l a b e he rfl hab
        exact dif_pos (⟨hab, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩ :
          IsStrictChain a b e)
      rw [e 0 0 2 _ _ rfl (by decide), e _ 1 2 (upperPart _ 0) _ (Nat.zero_sub _) (by decide),
        e _ 0 1 (lowerPart _ 0) _ rfl (by decide)]
      show (signComplex.d ((0 + 1 : ℕ) : ℤ) ((0 : ℕ) : ℤ)).hom (g 1 0 2 (fun _ => 1) h) = _
      simp only [g, signComplex]
      change _ = (((0 + 1 - ((0 : Fin 1) : ℕ) : ℕ) : ℤ).negOnePow •
        (((6 : ℤ), (0 : ℤ)) - signMul _ ((3 : ℤ), (0 : ℤ)) ((2 : ℤ), (0 : ℤ))) : ℤ × ℤ)
      simp [signMul])
  subst hX
  have hs : ∀ {a b : Fin 3} (c : Fin 0 → Fin 3), a < b → IsStrictChain a b c :=
    fun _ hab => ⟨hab, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩
  exact ⟨⟨_, f, f1, f2, f3, f4⟩, eq_of_heq (hf 0 0 1 _ (hs _ (by decide))),
    eq_of_heq (hf 0 1 2 _ (hs _ (by decide)))⟩

end Example

/-- The differential graded nerve is a quasicategory (Lurie, *Higher algebra*, 1.3.1.10). -/
theorem quasicategory_nerve (k : Type w) [CommRing k] (C : Type u) [EnrichedDGCategory.{v} k C] :
    SSet.Quasicategory (dgNerve k C) :=
  InfinityCat.quasicategory_dgNerve k C

end DGNerveSanity

end InfinityCat
