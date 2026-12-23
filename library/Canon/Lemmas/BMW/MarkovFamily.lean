import Canon.BMW.Tower

/-!
# Markov families on the tower of Birman–Murakami–Wenzl algebras

The standard maps of the tower on generators, and the predicate `BMWAlgebraB.IsMarkovFamily`: a
family of linear maps from the algebras `BMWAlgebraB R a z n` to a commutative `R`-algebra that
satisfies the conditions of a Markov trace, written without dividing by the loop value.  Values
in an algebra other than `R` are needed to move such families between base rings.

Every element of the algebra on `n + 2` strands is a combination of products `u * c * v`, where
`u` and `v` come from the algebra on `n + 1` strands and `c` is `1`, the last crossing generator
or the last cup–cap generator (`BMWAlgebraB.mem_lastSpan`).  It follows that a Markov family is
determined by its defining conditions as soon as the loop value is invertible
(`BMWAlgebraB.IsMarkovFamily.ext_of_isUnit`).

Over a field in which the loop value is not zero, `BMWAlgebraB.IsMarkovFamily.shifted` and
`BMWAlgebraB.isMarkovFamily_unshift` pass between a Markov family and a family indexed from one
strand on that has the properties of a Markov trace written with the inverse of the loop value.
-/

namespace BMWAlgebraB

universe u w

section Incl

variable {R : Type u} [CommRing R] (a z : Rˣ) {m n : ℕ} (h : m ≤ n)

/-- The standard map of the tower sends a crossing generator to the crossing generator with the
same index. -/
theorem incl_g (i : Fin (m - 1)) :
    incl a z h (g a z i : BMWAlgebraB R a z m) =
      (g a z (Fin.castLE (Nat.sub_le_sub_right h 1) i) : BMWAlgebraB R a z n) :=
  lift_g ..

/-- The standard map of the tower sends the inverse of a crossing generator to the inverse of
the crossing generator with the same index. -/
theorem incl_g_inv (i : Fin (m - 1)) :
    incl a z h (((g a z i)⁻¹ : (BMWAlgebraB R a z m)ˣ) : BMWAlgebraB R a z m) =
      (((g a z (Fin.castLE (Nat.sub_le_sub_right h 1) i))⁻¹ : (BMWAlgebraB R a z n)ˣ) :
        BMWAlgebraB R a z n) :=
  lift_g_inv ..

/-- The standard map of the tower sends a cup–cap generator to the cup–cap generator with the
same index. -/
theorem incl_e (i : Fin (m - 1)) :
    incl a z h (e a z i) = e a z (Fin.castLE (Nat.sub_le_sub_right h 1) i) :=
  lift_e ..

end Incl

section MarkovFamily

variable {R : Type u} [CommRing R] (a z : Rˣ)

/-- A family of linear maps `τ n` from the Birman–Murakami–Wenzl algebras on `n` strands to a
commutative `R`-algebra `M` is a Markov family when `τ 1 1 = 1`, the maps are compatible with
the tower, each is a trace, and for `x` on `n + 1` strands and the last generators on `n + 2`
strands `δ τ (x g) = a τ x`, `δ τ (x g⁻¹) = a⁻¹ τ x` and `δ τ (x e) = τ x`, where `δ` is the loop
value `BMWAlgebraB.delta a z`.  When `δ` is invertible these are the conditions
`τ (x g) = a δ⁻¹ τ x`, `τ (x g⁻¹) = a⁻¹ δ⁻¹ τ x`, `τ (x e) = δ⁻¹ τ x` of a Markov trace. -/
structure IsMarkovFamily {M : Type w} [CommRing M] [Algebra R M]
    (τ : ∀ n, BMWAlgebraB R a z n →ₗ[R] M) : Prop where
  one : τ 1 1 = 1
  tower : ∀ n (x : BMWAlgebraB R a z n), τ (n + 1) (incl a z (Nat.le_succ n) x) = τ n x
  comm : ∀ n (x y : BMWAlgebraB R a z n), τ n (x * y) = τ n (y * x)
  mul_g : ∀ n (x : BMWAlgebraB R a z (n + 1)),
    delta a z • τ (n + 2) (incl a z (Nat.le_succ (n + 1)) x *
      ((g a z (Fin.last n) : (BMWAlgebraB R a z (n + 2))ˣ) : BMWAlgebraB R a z (n + 2))) =
        (a : R) • τ (n + 1) x
  mul_g_inv : ∀ n (x : BMWAlgebraB R a z (n + 1)),
    delta a z • τ (n + 2) (incl a z (Nat.le_succ (n + 1)) x *
      (((g a z (Fin.last n))⁻¹ : (BMWAlgebraB R a z (n + 2))ˣ) : BMWAlgebraB R a z (n + 2))) =
        ((a⁻¹ : Rˣ) : R) • τ (n + 1) x
  mul_e : ∀ n (x : BMWAlgebraB R a z (n + 1)),
    delta a z • τ (n + 2) (incl a z (Nat.le_succ (n + 1)) x *
      (e a z (Fin.last n) : BMWAlgebraB R a z (n + 2))) = τ (n + 1) x

variable {a z}

/-- Composing a Markov family with a linear map that fixes `1` gives a Markov family. -/
theorem IsMarkovFamily.comp_linearMap {M : Type w} [CommRing M] [Algebra R M] {M' : Type*}
    [CommRing M'] [Algebra R M']
    {τ : ∀ n, BMWAlgebraB R a z n →ₗ[R] M} (h : IsMarkovFamily a z τ) (φ : M →ₗ[R] M')
    (hφ : φ 1 = 1) :
    IsMarkovFamily a z (fun n => φ ∘ₗ τ n) where
  one := by simp [h.one, hφ]
  tower n x := by simp [h.tower]
  comm n x y := by simp [h.comm n x y]
  mul_g n x := by
    simp only [LinearMap.comp_apply]
    rw [← map_smul, h.mul_g, map_smul]
  mul_g_inv n x := by
    simp only [LinearMap.comp_apply]
    rw [← map_smul, h.mul_g_inv, map_smul]
  mul_e n x := by
    simp only [LinearMap.comp_apply]
    rw [← map_smul, h.mul_e]

end MarkovFamily

section LastStrand

variable {R : Type u} [CommRing R] (a z : Rˣ)

/-- The standard maps of the tower compose. -/
theorem incl_incl {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) (x : BMWAlgebraB R a z l) :
    incl a z h₂ (incl a z h₁ x) = incl a z (h₁.trans h₂) x := by
  have h : (incl a z h₂).comp (incl a z h₁) = incl a z (h₁.trans h₂) :=
    algHom_ext a z
      (fun i => by rw [AlgHom.comp_apply, incl_g, incl_g, incl_g]; rfl)
      (fun i => by rw [AlgHom.comp_apply, incl_e, incl_e, incl_e]; rfl)
  exact DFunLike.congr_fun h x

/-- On at most one strand every element of the algebra is a scalar. -/
theorem exists_algebraMap_eq_of_le_one {n : ℕ} (hn : n ≤ 1) (x : BMWAlgebraB R a z n) :
    ∃ r : R, algebraMap R (BMWAlgebraB R a z n) r = x := by
  have hempty : ∀ i : Fin (n - 1), False := fun i => by have := i.2; omega
  refine BMWAlgebraB.induction a z (C := fun x => ∃ r, algebraMap R (BMWAlgebraB R a z n) r = x)
    (fun r => ⟨r, rfl⟩) (fun i => (hempty i).elim) (fun i => (hempty i).elim)
    (fun i => (hempty i).elim) ?_ ?_ x
  · rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r + s, map_add _ _ _⟩
  · rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r * s, map_mul _ _ _⟩

/-- The image of the algebra on `n` strands in the algebra on `n + 2` strands commutes with the
last crossing generator and with the last cup–cap generator. -/
theorem commute_incl_last (n : ℕ) (x : BMWAlgebraB R a z n) :
    Commute (incl a z (Nat.le_add_right n 2) x)
        ((g a z (Fin.last n) : (BMWAlgebraB R a z (n + 2))ˣ) : BMWAlgebraB R a z (n + 2)) ∧
      Commute (incl a z (Nat.le_add_right n 2) x)
        (e a z (Fin.last n) : BMWAlgebraB R a z (n + 2)) := by
  have hi : ∀ i : Fin (n - 1),
      (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_right n 2) 1) i).val + 2 ≤
        (Fin.last n : Fin (n + 2 - 1)).val := by
    intro i
    have := i.2
    simp only [Fin.val_castLE, Fin.val_last]
    omega
  refine BMWAlgebraB.induction a z (C := fun x =>
    Commute (incl a z (Nat.le_add_right n 2) x)
        ((g a z (Fin.last n) : (BMWAlgebraB R a z (n + 2))ˣ) : BMWAlgebraB R a z (n + 2)) ∧
      Commute (incl a z (Nat.le_add_right n 2) x)
        (e a z (Fin.last n) : BMWAlgebraB R a z (n + 2))) ?_ ?_ ?_ ?_ ?_ ?_ x
  · intro r
    rw [AlgHom.commutes]
    exact ⟨Algebra.commute_algebraMap_left r _, Algebra.commute_algebraMap_left r _⟩
  · intro i
    rw [incl_g]
    exact ⟨g_comm a z _ _ (hi i), g_e_comm a z _ _ (hi i)⟩
  · intro i
    rw [incl_g_inv]
    have h1 : Commute ((g a z (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_right n 2) 1) i) :
        (BMWAlgebraB R a z (n + 2))ˣ) : BMWAlgebraB R a z (n + 2))
        ((g a z (Fin.last n) : (BMWAlgebraB R a z (n + 2))ˣ) : BMWAlgebraB R a z (n + 2)) :=
      g_comm a z _ _ (hi i)
    have h2 : Commute ((g a z (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_right n 2) 1) i) :
        (BMWAlgebraB R a z (n + 2))ˣ) : BMWAlgebraB R a z (n + 2))
        (e a z (Fin.last n) : BMWAlgebraB R a z (n + 2)) :=
      g_e_comm a z _ _ (hi i)
    exact ⟨h1.units_inv_left, h2.units_inv_left⟩
  · intro i
    rw [incl_e]
    exact ⟨e_g_comm a z _ _ (hi i), e_comm a z _ _ (hi i)⟩
  · rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    rw [map_add]
    exact ⟨h1.add_left h3, h2.add_left h4⟩
  · rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    rw [map_mul]
    exact ⟨h1.mul_left h3, h2.mul_left h4⟩

/-- The last crossing generator of the algebra on `n + 2` strands, as an element. -/
abbrev gLast (n : ℕ) : BMWAlgebraB R a z (n + 2) :=
  ((g a z (Fin.last n) : (BMWAlgebraB R a z (n + 2))ˣ) : BMWAlgebraB R a z (n + 2))

/-- The last cup–cap generator of the algebra on `n + 2` strands. -/
abbrev eLast (n : ℕ) : BMWAlgebraB R a z (n + 2) :=
  e a z (Fin.last n)

/-- The submodule of the algebra on `n + 2` strands spanned by the products `u * c * v`, where
`u` and `v` come from the algebra on `n + 1` strands and `c` is `1`, the last crossing generator
or the last cup–cap generator. -/
def lastSpan (n : ℕ) : Submodule R (BMWAlgebraB R a z (n + 2)) :=
  Submodule.span R {x | ∃ (u v : BMWAlgebraB R a z (n + 1)) (c : BMWAlgebraB R a z (n + 2)),
    (c = 1 ∨ c = gLast a z n ∨ c = eLast a z n) ∧
      x = incl a z (Nat.le_succ (n + 1)) u * c * incl a z (Nat.le_succ (n + 1)) v}

variable {a z}

/-- A product `u * c * v` of the spanning set lies in the span. -/
theorem mul_mul_mem_lastSpan {n : ℕ} (u v : BMWAlgebraB R a z (n + 1))
    {c : BMWAlgebraB R a z (n + 2)} (hc : c = 1 ∨ c = gLast a z n ∨ c = eLast a z n) :
    incl a z (Nat.le_succ (n + 1)) u * c * incl a z (Nat.le_succ (n + 1)) v ∈ lastSpan a z n :=
  Submodule.subset_span ⟨u, v, c, hc, rfl⟩

/-- The element `1` and the last two generators lie in the span. -/
theorem mem_lastSpan_of_mid {n : ℕ} {c : BMWAlgebraB R a z (n + 2)}
    (hc : c = 1 ∨ c = gLast a z n ∨ c = eLast a z n) : c ∈ lastSpan a z n := by
  have h := mul_mul_mem_lastSpan (1 : BMWAlgebraB R a z (n + 1)) 1 hc
  rwa [map_one, one_mul, mul_one] at h

/-- The span is stable under left multiplication by the image of the algebra on `n + 1`
strands. -/
theorem incl_mul_mem_lastSpan {n : ℕ} (w : BMWAlgebraB R a z (n + 1))
    {s : BMWAlgebraB R a z (n + 2)} (hs : s ∈ lastSpan a z n) :
    incl a z (Nat.le_succ (n + 1)) w * s ∈ lastSpan a z n := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, v, c, hc, rfl⟩ := hx
    rw [← mul_assoc, ← mul_assoc, ← map_mul]
    exact mul_mul_mem_lastSpan _ _ hc
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

/-- The span is stable under right multiplication by the image of the algebra on `n + 1`
strands. -/
theorem mul_incl_mem_lastSpan {n : ℕ} (w : BMWAlgebraB R a z (n + 1))
    {s : BMWAlgebraB R a z (n + 2)} (hs : s ∈ lastSpan a z n) :
    s * incl a z (Nat.le_succ (n + 1)) w ∈ lastSpan a z n := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, v, c, hc, rfl⟩ := hx
    rw [mul_assoc, ← map_mul]
    exact mul_mul_mem_lastSpan _ _ hc
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

/-- A product of two of the last generators is a combination of `1` and the last generators. -/
theorem last_mul_last_mem {n : ℕ} {X Y : BMWAlgebraB R a z (n + 2)}
    (hX : X = gLast a z n ∨ X = eLast a z n) (hY : Y = gLast a z n ∨ Y = eLast a z n) :
    X * Y ∈ lastSpan a z n := by
  have h1 : (1 : BMWAlgebraB R a z (n + 2)) ∈ lastSpan a z n := mem_lastSpan_of_mid (Or.inl rfl)
  have hg : gLast a z n ∈ lastSpan a z n := mem_lastSpan_of_mid (Or.inr (Or.inl rfl))
  have he : eLast a z n ∈ lastSpan a z n := mem_lastSpan_of_mid (Or.inr (Or.inr rfl))
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
  · rw [gLast, g_mul_g]
    exact sub_mem (Submodule.smul_mem _ _ (add_mem hg (Submodule.smul_mem _ _ he))) h1
  · rw [gLast, eLast, g_mul_e]
    exact Submodule.smul_mem _ _ he
  · rw [gLast, eLast, e_mul_g]
    exact Submodule.smul_mem _ _ he
  · rw [eLast, e_mul_e]
    exact Submodule.smul_mem _ _ he

/-- Between two of the last generators on `n + 3` strands, the image of `1` or of a last
generator on `n + 2` strands can be removed, by the relations between neighbours. -/
theorem last_mul_incl_mid_mul_last_mem {n : ℕ} {c : BMWAlgebraB R a z (n + 2)}
    (hc : c = 1 ∨ c = gLast a z n ∨ c = eLast a z n)
    {X Y : BMWAlgebraB R a z (n + 1 + 2)}
    (hX : X = gLast a z (n + 1) ∨ X = eLast a z (n + 1))
    (hY : Y = gLast a z (n + 1) ∨ Y = eLast a z (n + 1)) :
    X * incl a z (Nat.le_succ (n + 1 + 1)) c * Y ∈ lastSpan a z (n + 1) := by
  have hpL : (Fin.last (n + 1) : Fin (n + 1 + 2 - 1)).val =
      (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ (n + 1 + 1)) 1)
        (Fin.last n : Fin (n + 1 + 1 - 1))).val + 1 := by
    simp only [Fin.val_castLE, Fin.val_last]
  have hιg : incl a z (Nat.le_succ (n + 1 + 1)) (gLast a z n) =
      ((g a z (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ (n + 1 + 1)) 1)
        (Fin.last n : Fin (n + 1 + 1 - 1))) : (BMWAlgebraB R a z (n + 1 + 2))ˣ) :
          BMWAlgebraB R a z (n + 1 + 2)) := incl_g a z _ _
  have hιgi : incl a z (Nat.le_succ (n + 1 + 1))
      (((g a z (Fin.last n))⁻¹ : (BMWAlgebraB R a z (n + 2))ˣ) : BMWAlgebraB R a z (n + 2)) =
      (((g a z (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ (n + 1 + 1)) 1)
        (Fin.last n : Fin (n + 1 + 1 - 1))))⁻¹ : (BMWAlgebraB R a z (n + 1 + 2))ˣ) :
          BMWAlgebraB R a z (n + 1 + 2)) := incl_g_inv a z _ _
  have hιe : incl a z (Nat.le_succ (n + 1 + 1)) (eLast a z n) =
      e a z (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ (n + 1 + 1)) 1)
        (Fin.last n : Fin (n + 1 + 1 - 1))) := incl_e a z _ _
  have hL : eLast a z (n + 1) ∈ lastSpan a z (n + 1) :=
    mem_lastSpan_of_mid (Or.inr (Or.inr rfl))
  rcases hc with rfl | rfl | rfl
  · rw [map_one, mul_one]
    exact last_mul_last_mem hX hY
  · rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · rw [hιg, ← g_braid a z _ _ hpL, ← hιg]
      exact mul_mul_mem_lastSpan _ _ (Or.inr (Or.inl rfl))
    · rw [hιg, g_g_e a z _ _ (Or.inr hpL), ← hιe]
      exact incl_mul_mem_lastSpan _ hL
    · rw [hιg, e_g_g a z _ _ (Or.inr hpL), ← hιe]
      exact mul_incl_mem_lastSpan _ hL
    · rw [hιg, e_g_e a z _ _ (Or.inr hpL)]
      exact Submodule.smul_mem _ _ hL
  · rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · rw [hιe, g_e_g a z _ _ (Or.inl hpL), ← hιgi]
      exact mul_mul_mem_lastSpan _ _ (Or.inr (Or.inr rfl))
    · rw [hιe, g_e_e a z _ _ (Or.inl hpL), ← hιgi]
      exact incl_mul_mem_lastSpan _ hL
    · rw [hιe, e_e_g a z _ _ (Or.inl hpL), ← hιgi]
      exact mul_incl_mem_lastSpan _ hL
    · rw [hιe, e_e_e a z _ _ (Or.inr hpL)]
      exact hL

/-- Between two of the last generators on `n + 3` strands, the image of an element that lies
in the span on `n + 2` strands can be moved out. -/
theorem last_mul_incl_mul_last_mem_of_mem {n : ℕ} {u : BMWAlgebraB R a z (n + 2)}
    (hu : u ∈ lastSpan a z n) {X Y : BMWAlgebraB R a z (n + 1 + 2)}
    (hX : X = gLast a z (n + 1) ∨ X = eLast a z (n + 1))
    (hY : Y = gLast a z (n + 1) ∨ Y = eLast a z (n + 1)) :
    X * incl a z (Nat.le_succ (n + 1 + 1)) u * Y ∈ lastSpan a z (n + 1) := by
  have hcomm : ∀ (p : BMWAlgebraB R a z (n + 1)) (W : BMWAlgebraB R a z (n + 1 + 2)),
      (W = gLast a z (n + 1) ∨ W = eLast a z (n + 1)) →
        Commute (incl a z (Nat.le_succ (n + 1 + 1)) (incl a z (Nat.le_succ (n + 1)) p)) W := by
    intro p W hW
    rw [incl_incl]
    rcases hW with rfl | rfl
    · exact (commute_incl_last a z (n + 1) p).1
    · exact (commute_incl_last a z (n + 1) p).2
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, q, c, hc, rfl⟩ := hx
    have h1 := hcomm p X hX
    have h2 := hcomm q Y hY
    have key : X * incl a z (Nat.le_succ (n + 1 + 1))
          (incl a z (Nat.le_succ (n + 1)) p * c * incl a z (Nat.le_succ (n + 1)) q) * Y =
        incl a z (Nat.le_succ (n + 1 + 1)) (incl a z (Nat.le_succ (n + 1)) p) *
          (X * incl a z (Nat.le_succ (n + 1 + 1)) c * Y) *
            incl a z (Nat.le_succ (n + 1 + 1)) (incl a z (Nat.le_succ (n + 1)) q) := by
      rw [map_mul, map_mul]
      simp only [mul_assoc]
      rw [← mul_assoc X, ← h1.eq, h2.eq]
      simp only [mul_assoc]
    rw [key]
    exact mul_incl_mem_lastSpan _
      (incl_mul_mem_lastSpan _ (last_mul_incl_mid_mul_last_mem hc hX hY))
  | zero => rw [map_zero, mul_zero, zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, mul_add, add_mul]; exact add_mem hx hy
  | smul r x _ hx =>
    rw [map_smul, mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ r hx

/-- Between two of the last generators on two strands, a scalar can be moved out. -/
theorem last_mul_incl_mul_last_mem_zero (u : BMWAlgebraB R a z (0 + 1))
    {X Y : BMWAlgebraB R a z (0 + 2)}
    (hX : X = gLast a z 0 ∨ X = eLast a z 0) (hY : Y = gLast a z 0 ∨ Y = eLast a z 0) :
    X * incl a z (Nat.le_succ (0 + 1)) u * Y ∈ lastSpan a z 0 := by
  obtain ⟨r, rfl⟩ := exists_algebraMap_eq_of_le_one a z (le_refl 1) u
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
  exact Submodule.smul_mem _ r (last_mul_last_mem hX hY)

/-- If the images of the algebra on `n + 1` strands can be moved out from between two of the last
generators, then the span is the whole algebra on `n + 2` strands. -/
theorem mem_lastSpan_of_forall {n : ℕ}
    (F : ∀ (u : BMWAlgebraB R a z (n + 1)) (X Y : BMWAlgebraB R a z (n + 2)),
      (X = gLast a z n ∨ X = eLast a z n) → (Y = gLast a z n ∨ Y = eLast a z n) →
        X * incl a z (Nat.le_succ (n + 1)) u * Y ∈ lastSpan a z n)
    (x : BMWAlgebraB R a z (n + 2)) : x ∈ lastSpan a z n := by
  have h1 : (1 : BMWAlgebraB R a z (n + 2)) ∈ lastSpan a z n := mem_lastSpan_of_mid (Or.inl rfl)
  -- left multiplication by one of the last generators preserves the span
  have hlast : ∀ X : BMWAlgebraB R a z (n + 2), (X = gLast a z n ∨ X = eLast a z n) →
      ∀ s ∈ lastSpan a z n, X * s ∈ lastSpan a z n := by
    intro X hX s hs
    induction hs using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, v, c, hc, rfl⟩ := hy
      rcases hc with rfl | hc
      · have h := mul_mul_mem_lastSpan (1 : BMWAlgebraB R a z (n + 1)) (u * v)
          (c := X) (Or.inr hX)
        rw [map_one, one_mul, map_mul] at h
        rwa [mul_one]
      · rw [← mul_assoc, ← mul_assoc]
        exact mul_incl_mem_lastSpan _ (F u X c hX hc)
    | zero => rw [mul_zero]; exact zero_mem _
    | add y y' _ _ hy hy' => rw [mul_add]; exact add_mem hy hy'
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
  -- every generator on `n + 2` strands is a last generator or comes from `n + 1` strands
  have hgen : ∀ i : Fin (n + 2 - 1), i = Fin.last n ∨
      ∃ j : Fin (n + 1 - 1), i = Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ (n + 1)) 1) j := by
    intro i
    rcases Nat.lt_or_ge i.val n with h | h
    · exact Or.inr ⟨⟨i.val, h⟩, Fin.ext rfl⟩
    · refine Or.inl (Fin.ext ?_)
      have := i.2
      simp only [Fin.val_last]
      omega
  have hg : ∀ i : Fin (n + 2 - 1), ∀ s ∈ lastSpan a z n,
      ((g a z i : (BMWAlgebraB R a z (n + 2))ˣ) : BMWAlgebraB R a z (n + 2)) * s ∈
        lastSpan a z n := by
    intro i s hs
    rcases hgen i with rfl | ⟨j, rfl⟩
    · exact hlast _ (Or.inl rfl) s hs
    · rw [← incl_g a z (Nat.le_succ (n + 1)) j]
      exact incl_mul_mem_lastSpan _ hs
  have he : ∀ i : Fin (n + 2 - 1), ∀ s ∈ lastSpan a z n,
      (e a z i : BMWAlgebraB R a z (n + 2)) * s ∈ lastSpan a z n := by
    intro i s hs
    rcases hgen i with rfl | ⟨j, rfl⟩
    · exact hlast _ (Or.inr rfl) s hs
    · rw [← incl_e a z (Nat.le_succ (n + 1)) j]
      exact incl_mul_mem_lastSpan _ hs
  have key : ∀ s ∈ lastSpan a z n, x * s ∈ lastSpan a z n := by
    refine BMWAlgebraB.induction a z (C := fun x => ∀ s ∈ lastSpan a z n, x * s ∈ lastSpan a z n)
      ?_ hg ?_ he ?_ ?_ x
    · intro r s hs
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ r hs
    · intro i s hs
      rw [eq_sub_of_add_eq' (skein a z i), sub_mul, smul_mul_assoc, add_mul, one_mul]
      exact sub_mem (Submodule.smul_mem _ _ (add_mem hs (he i s hs))) (hg i s hs)
    · intro x y hx hy s hs
      rw [add_mul]
      exact add_mem (hx s hs) (hy s hs)
    · intro x y hx hy s hs
      rw [mul_assoc]
      exact hx _ (hy s hs)
  have := key 1 h1
  rwa [mul_one] at this

variable (a z)

/-- Every element of the algebra on `n + 2` strands is a combination of products `u * c * v`,
where `u` and `v` come from the algebra on `n + 1` strands and `c` is `1`, the last crossing
generator or the last cup–cap generator. -/
theorem mem_lastSpan (n : ℕ) (x : BMWAlgebraB R a z (n + 2)) : x ∈ lastSpan a z n := by
  induction n with
  | zero =>
    exact mem_lastSpan_of_forall (fun u X Y hX hY => last_mul_incl_mul_last_mem_zero u hX hY) x
  | succ n ih =>
    exact mem_lastSpan_of_forall
      (fun u X Y hX hY => last_mul_incl_mul_last_mem_of_mem (ih u) hX hY) x

variable {a z}

/-- A Markov family is determined by its defining conditions when the loop value is
invertible: two Markov families with values in the same algebra are equal. -/
theorem IsMarkovFamily.ext_of_isUnit {M : Type w} [CommRing M] [Algebra R M]
    {τ τ' : ∀ n, BMWAlgebraB R a z n →ₗ[R] M} (hδ : IsUnit (delta a z))
    (h : IsMarkovFamily a z τ) (h' : IsMarkovFamily a z τ') : τ = τ' := by
  have succ : ∀ n, τ (n + 1) = τ' (n + 1) := by
    intro n
    induction n with
    | zero =>
      ext x
      obtain ⟨r, rfl⟩ := exists_algebraMap_eq_of_le_one a z (le_refl 1) x
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h.one, h'.one]
    | succ n ih =>
      ext x
      have hx := mem_lastSpan a z n x
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨u, v, c, hc, rfl⟩ := hy
        rw [h.comm, h'.comm, ← mul_assoc, ← map_mul]
        rcases hc with rfl | rfl | rfl
        · rw [mul_one, h.tower, h'.tower, ih]
        · apply hδ.smul_left_cancel.1
          rw [h.mul_g, h'.mul_g, ih]
        · apply hδ.smul_left_cancel.1
          rw [h.mul_e, h'.mul_e, ih]
      | zero => rw [map_zero, map_zero]
      | add y y' _ _ hy hy' => rw [map_add, map_add, hy, hy']
      | smul r y _ hy => rw [map_smul, map_smul, hy]
  funext n
  cases n with
  | zero =>
    ext x
    rw [← h.tower 0 x, ← h'.tower 0 x, succ 0]
  | succ n => exact succ n

end LastStrand

section Shifted

variable {K : Type*} [Field K] {a z : Kˣ}

/-- The loop value, written with division. -/
theorem delta_eq_div (a z : Kˣ) : delta a z = ((a : K) + (a : K)⁻¹) / (z : K) - 1 := by
  simp [delta, div_eq_mul_inv]

/-- A Markov family, read from one strand on, has the properties of a Markov trace in the form
with the inverse of the loop value. -/
theorem IsMarkovFamily.shifted {τ : ∀ n, BMWAlgebraB K a z n →ₗ[K] K} (h : IsMarkovFamily a z τ)
    {δ : K} (hδ : δ = ((a : K) + (a : K)⁻¹) / (z : K) - 1) (hδ0 : δ ≠ 0) :
    τ 1 1 = 1 ∧
      (∀ (n : ℕ) (x : BMWAlgebraB K a z (n + 1)),
        τ (n + 1 + 1) (incl a z (Nat.le_succ (n + 1)) x) = τ (n + 1) x) ∧
      (∀ (n : ℕ) (x y : BMWAlgebraB K a z (n + 1)), τ (n + 1) (x * y) = τ (n + 1) (y * x)) ∧
      (∀ (n : ℕ) (x : BMWAlgebraB K a z (n + 1)),
        τ (n + 1 + 1) (incl a z (Nat.le_succ (n + 1)) x *
            (g a z (Fin.last n) : (BMWAlgebraB K a z (n + 1 + 1))ˣ)) =
          (a : K) * δ⁻¹ * τ (n + 1) x ∧
        τ (n + 1 + 1) (incl a z (Nat.le_succ (n + 1)) x *
            ((g a z (Fin.last n))⁻¹ : (BMWAlgebraB K a z (n + 1 + 1))ˣ)) =
          (a : K)⁻¹ * δ⁻¹ * τ (n + 1) x) ∧
      (∀ (n : ℕ) (x : BMWAlgebraB K a z (n + 1)),
        τ (n + 1 + 1) (incl a z (Nat.le_succ (n + 1)) x *
            (e a z (Fin.last n) : BMWAlgebraB K a z (n + 1 + 1))) =
          δ⁻¹ * τ (n + 1) x) := by
  have hd : delta a z = δ := by rw [hδ, delta_eq_div]
  refine ⟨h.one, fun n x => h.tower (n + 1) x, fun n x y => h.comm (n + 1) x y,
    fun n x => ⟨?_, ?_⟩, fun n x => ?_⟩
  · have := h.mul_g n x
    rw [hd, smul_eq_mul, smul_eq_mul] at this
    rw [mul_assoc, mul_left_comm, ← this, inv_mul_cancel_left₀ hδ0]
  · have := h.mul_g_inv n x
    rw [hd, smul_eq_mul, smul_eq_mul, Units.val_inv_eq_inv_val] at this
    rw [mul_assoc, mul_left_comm, ← this, inv_mul_cancel_left₀ hδ0]
  · have := h.mul_e n x
    rw [hd, smul_eq_mul] at this
    rw [← this, inv_mul_cancel_left₀ hδ0]

/-- A family of linear maps on the algebras on one strand or more, extended to the algebra on no
strand through the standard map of the tower. -/
noncomputable def unshift (tr : ∀ n : ℕ, BMWAlgebraB K a z (n + 1) →ₗ[K] K) :
    ∀ n : ℕ, BMWAlgebraB K a z n →ₗ[K] K
  | 0 => tr 0 ∘ₗ (incl a z (Nat.le_succ 0)).toLinearMap
  | n + 1 => tr n

/-- A family of linear maps on the algebras on one strand or more that has the properties of a
Markov trace, in the form with the inverse of the loop value, extends to a Markov family. -/
theorem isMarkovFamily_unshift {tr : ∀ n : ℕ, BMWAlgebraB K a z (n + 1) →ₗ[K] K}
    {δ : K} (hδ : δ = ((a : K) + (a : K)⁻¹) / (z : K) - 1) (hδ0 : δ ≠ 0)
    (h : tr 0 1 = 1 ∧
      (∀ (n : ℕ) (x : BMWAlgebraB K a z (n + 1)),
        tr (n + 1) (incl a z (Nat.le_succ (n + 1)) x) = tr n x) ∧
      (∀ (n : ℕ) (x y : BMWAlgebraB K a z (n + 1)), tr n (x * y) = tr n (y * x)) ∧
      (∀ (n : ℕ) (x : BMWAlgebraB K a z (n + 1)),
        tr (n + 1) (incl a z (Nat.le_succ (n + 1)) x *
            (g a z (Fin.last n) : (BMWAlgebraB K a z (n + 1 + 1))ˣ)) =
          (a : K) * δ⁻¹ * tr n x ∧
        tr (n + 1) (incl a z (Nat.le_succ (n + 1)) x *
            ((g a z (Fin.last n))⁻¹ : (BMWAlgebraB K a z (n + 1 + 1))ˣ)) =
          (a : K)⁻¹ * δ⁻¹ * tr n x) ∧
      (∀ (n : ℕ) (x : BMWAlgebraB K a z (n + 1)),
        tr (n + 1) (incl a z (Nat.le_succ (n + 1)) x *
            (e a z (Fin.last n) : BMWAlgebraB K a z (n + 1 + 1))) =
          δ⁻¹ * tr n x)) :
    IsMarkovFamily a z (unshift tr) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hd : delta a z = δ := by rw [hδ, delta_eq_div]
  refine ⟨h1, fun n x => ?_, fun n x y => ?_, fun n x => ?_, fun n x => ?_, fun n x => ?_⟩
  · cases n with
    | zero => rfl
    | succ n => exact h2 n x
  · cases n with
    | zero =>
      change tr 0 (incl a z (Nat.le_succ 0) (x * y)) = tr 0 (incl a z (Nat.le_succ 0) (y * x))
      rw [map_mul (incl a z (Nat.le_succ 0)), map_mul (incl a z (Nat.le_succ 0)), h3]
    | succ n => exact h3 n x y
  · change delta a z • tr (n + 1) _ = (a : K) • tr n x
    rw [(h4 n x).1, hd, smul_eq_mul, smul_eq_mul, mul_left_comm, mul_assoc,
      inv_mul_cancel_left₀ hδ0]
  · change delta a z • tr (n + 1) _ = ((a⁻¹ : Kˣ) : K) • tr n x
    rw [(h4 n x).2, hd, smul_eq_mul, smul_eq_mul, Units.val_inv_eq_inv_val, mul_left_comm,
      mul_assoc, inv_mul_cancel_left₀ hδ0]
  · change delta a z • tr (n + 1) _ = tr n x
    rw [h5 n x, hd, smul_eq_mul, mul_inv_cancel_left₀ hδ0]

end Shifted

end BMWAlgebraB
