/-
A vertical homeomorphism of a manifold that is flat away from a plane.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Basic
import Canon.Lemmas.StatementNotions.PLTopology.Affine

/-!
# Vertical homeomorphisms

A subset `W` of `ℝ⁵ × V` that is flat away from the plane of two directions has a piecewise-linear
homeomorphism along the last direction that is the identity on the core and lowers the strip between
the two flat parts, of height `N`, by `N`.

## Main results

* `KirbySiebenmann.IsFlatOutside.exists_shear`.
-/

open Set Topology PLBlob PLTopology

noncomputable section

namespace KirbySiebenmann

/-- The height of the image of a point of height `t`, at distance `r` from the axis. -/
def dropHeight (N r t : ℝ) : ℝ :=
  max (t - N) (min (min t (-1 + (N + 1) * (t + 1)))
    (min (1 + (t - 1) / (N + 1)) (t - N + N * max 0 (2 - r))))

variable {N r t s : ℝ}

theorem le_dropHeight_iff (hN : 0 < N) : s ≤ dropHeight N r t ↔ -t ≤ dropHeight N r (-s) := by
  have e (a b : ℝ) : a ≤ 1 + (b - 1) / (N + 1) ↔ (a - 1) * (N + 1) ≤ b - 1 := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith)]
  simp only [dropHeight, le_max_iff, le_min_iff, e]
  constructor <;> rintro (h | ⟨⟨h₁, h₂⟩, h₃, h₄⟩) <;>
    first | exact .inl (by linarith) | refine .inr ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem dropHeight_le_iff (hN : 0 < N) : dropHeight N r t ≤ s ↔ dropHeight N r (-s) ≤ -t := by
  have e (a b : ℝ) : 1 + (b - 1) / (N + 1) ≤ a ↔ b - 1 ≤ (a - 1) * (N + 1) := by
    rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
  simp only [dropHeight, max_le_iff, min_le_iff, e]
  constructor <;> rintro ⟨h', (h | h) | h | h⟩ <;> refine ⟨by linarith, ?_⟩
  · exact .inl (.inl (by linarith))
  · exact .inr (.inl (by linarith))
  · exact .inl (.inr (by linarith))
  · exact .inr (.inr (by linarith))
  · exact .inl (.inl (by linarith))
  · exact .inr (.inl (by linarith))
  · exact .inl (.inr (by linarith))
  · exact .inr (.inr (by linarith))

theorem dropHeight_neg_dropHeight (hN : 0 < N) : dropHeight N r (-dropHeight N r t) = -t :=
  ((dropHeight_le_iff hN).1 le_rfl).antisymm ((le_dropHeight_iff hN).1 le_rfl)

/-- The height does not change on the core. -/
theorem dropHeight_eq_self (hN : 0 < N) (hr : r ≤ 1) (h : -1 ≤ t) (h' : t ≤ 1) :
    dropHeight N r t = t := by
  have e : t ≤ 1 + (t - 1) / (N + 1) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith)]
    nlinarith
  have h2 := le_max_right 0 (2 - r)
  rw [dropHeight, min_eq_left (by nlinarith : t ≤ -1 + (N + 1) * (t + 1)), min_eq_left,
    max_eq_right (by linarith)]
  exact le_min e (by nlinarith)

variable {x : Fin 5 → ℝ}

/-- The height drops by `N` far from the axis, and outside of the strip. -/
theorem dropHeight_eq_sub (hN : 0 < N)
    (h : 2 ≤ max |x 0| |x 1| ∨ t ≤ -level x ∨ level x + N ≤ t) :
    dropHeight N (max |x 0| |x 1|) t = t - N := by
  refine max_eq_left ?_
  by_cases hr : 2 ≤ max |x 0| |x 1|
  · refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
    rw [max_eq_left (by linarith), mul_zero, add_zero]
  have e : level x = 2 := by
    rw [level, min_eq_left (by linarith), max_eq_right (by norm_num)]
  rw [e] at h
  rcases h with h | h | h
  · exact absurd h hr
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans (by nlinarith))
  · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
    rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
    nlinarith

theorem dropHeight_neg_level (hN : 0 < N) :
    dropHeight N (max |x 0| |x 1|) (-level x) = -level x - N :=
  dropHeight_eq_sub hN (.inr (.inl le_rfl))

theorem dropHeight_le_level_iff (hN : 0 < N) :
    dropHeight N (max |x 0| |x 1|) t ≤ level x ↔ t ≤ level x + N := by
  rw [dropHeight_le_iff hN, dropHeight_neg_level hN]
  constructor <;> intro h <;> linarith

/-- The map of `ℝ⁵` that changes the height only. -/
def shear (N : ℝ) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  Function.update x 4 (dropHeight N (max |x 0| |x 1|) (x 4))

/-- The reflection of `ℝ⁵` in the last coordinate. -/
def flip (x : Fin 5 → ℝ) : Fin 5 → ℝ := Function.update x 4 (-x 4)

@[simp] theorem shear_of_ne {i : Fin 5} (hi : i ≠ 4) : shear N x i = x i :=
  Function.update_of_ne hi _ _

@[simp] theorem shear_four : shear N x 4 = dropHeight N (max |x 0| |x 1|) (x 4) :=
  Function.update_self _ _ _

@[simp] theorem flip_of_ne {i : Fin 5} (hi : i ≠ 4) : flip x i = x i := Function.update_of_ne hi _ _

@[simp] theorem flip_four : flip x 4 = -x 4 := Function.update_self _ _ _

@[simp] theorem flip_flip : flip (flip x) = x := by
  ext i
  by_cases hi : i = 4
  · subst hi; simp
  · simp [hi]

theorem shear_flip_shear (hN : 0 < N) : shear N (flip (shear N x)) = flip x := by
  ext i
  by_cases hi : i = 4
  · subst hi
    simp [dropHeight_neg_dropHeight hN]
  · simp [hi]

/-- The levels of the flat parts do not depend on the height. -/
theorem level_shear : level (shear N x) = level x := by
  simp [level]

/-- The map is a translation far from the axis, and outside of the strip between the flat parts. -/
theorem shear_eq_sub (hN : 0 < N)
    (h : 2 ≤ |x 0| ∨ 2 ≤ |x 1| ∨ x 4 ≤ -level x ∨ level x + N ≤ x 4) :
    shear N x = x - Pi.single 4 N := by
  ext i
  by_cases hi : i = 4
  · subst hi
    rw [shear_four, dropHeight_eq_sub hN (by simpa [or_assoc] using h)]
    simp
  · simp [hi]

theorem shear_add {i : Fin 5} (hi : i = 2 ∨ i = 3) (a : ℝ) :
    shear N (x + Pi.single i a) = shear N x + Pi.single i a := by
  have h (j : Fin 5) (hj : j ≠ i) : (x + Pi.single i a : Fin 5 → ℝ) j = x j := by simp [hj]
  have h0 := h 0 (by rcases hi with rfl | rfl <;> decide)
  have h1 := h 1 (by rcases hi with rfl | rfl <;> decide)
  have h4 := h 4 (by rcases hi with rfl | rfl <;> decide)
  ext j
  by_cases hj : j = 4
  · subst hj
    rw [shear_four, h0, h1, h4, Pi.add_apply, shear_four,
      Pi.single_eq_of_ne (by rcases hi with rfl | rfl <;> decide), add_zero]
  · simp [hj]

theorem shear_four_le_iff (hN : 0 < N) : shear N x 4 ≤ level x ↔ x 4 ≤ level x + N := by
  rw [shear_four, dropHeight_le_level_iff hN]

theorem isPLOn_shear (s : Set (Fin 5 → ℝ)) : IsPLOn (shear N) s := by
  have a (i : Fin 5) (b c : ℝ) : IsPLOn (fun x : Fin 5 → ℝ => b * x i + c) s :=
    isPLOn_affine ((b • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).toAffineMap +
      AffineMap.const ℝ _ c) s
  have m (i : Fin 5) : IsPLOn (fun x : Fin 5 → ℝ => |x i|) s :=
    ((a i 1 0).max (a i (-1) 0)).congr fun x _ => by simp [abs]
  have h := (isPLOn_affine (LinearMap.mulLeft ℝ N).toAffineMap univ).comp
    ((isPLOn_const 0 s).max ((isPLOn_const 2 s).sub ((m 0).max (m 1)))) (mapsTo_univ _ _)
  refine isPLOn_pi fun i => ?_
  by_cases hi : i = 4
  · subst hi
    refine ((a 4 1 (-N)).max (((a 4 1 0).min (a 4 (N + 1) N)).min
      ((a 4 (N + 1)⁻¹ (1 - (N + 1)⁻¹)).min ((a 4 1 (-N)).add h)))).congr fun x _ => ?_
    simp only [shear_four, dropHeight, Function.comp_apply, LinearMap.coe_toAffineMap,
      LinearMap.mulLeft_apply]
    congr 3 <;> ring_nf
  · exact (isPLOn_apply i s).congr fun x _ => shear_of_ne hi

theorem isPLOn_flip (s : Set (Fin 5 → ℝ)) : IsPLOn flip s := by
  refine isPLOn_pi fun i => ?_
  by_cases hi : i = 4
  · subst hi
    exact ((isPLOn_const 0 s).sub (isPLOn_apply 4 s)).congr fun x _ => by simp
  · exact (isPLOn_apply i s).congr fun x _ => flip_of_ne hi

theorem isFar_flip {c : ℝ} : IsFar c (flip x) ↔ IsFar c x := by
  simp [IsFar]

theorem isFar_shear (hN : 0 < N) (h : IsFar 1 x) : IsFar 1 (shear N x) := by
  rcases h with h | h | h
  · exact .inl (by simpa using h)
  · exact .inr (.inl (by simpa using h))
  by_cases h0 : 1 ≤ |x 0|
  · exact .inl (by simpa using h0)
  by_cases h1 : 1 ≤ |x 1|
  · exact .inr (.inl (by simpa using h1))
  have hr : max |x 0| |x 1| ≤ 1 := max_le (not_le.1 h0).le (not_le.1 h1).le
  refine .inr (.inr ?_)
  rw [shear_four]
  rcases le_abs.1 h with h | h
  · refine le_abs.2 (.inl ?_)
    have := (le_dropHeight_iff hN (r := max |x 0| |x 1|) (t := x 4) (s := 1)).2 ?_
    · exact this
    · rw [dropHeight_eq_self hN hr le_rfl (by norm_num)]
      linarith
  · refine le_abs.2 (.inr ?_)
    have := (dropHeight_le_iff hN (r := max |x 0| |x 1|) (t := x 4) (s := -1)).2 ?_
    · linarith
    · rw [neg_neg, dropHeight_eq_self hN hr (by norm_num) le_rfl]
      linarith

theorem shear_eq_self (hN : 0 < N) (h : ¬ IsFar 1 x) : shear N x = x := by
  simp only [IsFar, not_or, not_le] at h
  have h4 := abs_lt.1 h.2.2
  rw [shear, dropHeight_eq_self hN (max_le h.1.le h.2.1.le) h4.1.le h4.2.le, Function.update_eq_self]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Set ((Fin 5 → ℝ) × V)}

/-- **The vertical homeomorphism** of a flat manifold. -/
theorem IsFlatOutside.exists_shear (hW : IsFlatOutside W) (hN : 0 < N) :
    ∃ ρ : PLHomeo W W, ∀ p : W, (ρ p).1 = (shear N p.1.1, p.1.2) := by
  have mem {f : (Fin 5 → ℝ) → Fin 5 → ℝ} (h : ∀ x, IsFar 1 x → IsFar 1 (f x))
      (h' : ∀ x, ¬ IsFar 1 x → f x = x) (p : W) : (f p.1.1, p.1.2) ∈ W := by
    by_cases hp : IsFar 1 p.1.1
    · exact (hW.mem_iff _ _ (h _ hp)).2 ((hW.mem_iff _ _ hp).1 p.2)
    · rw [h' _ hp]
      exact p.2
  have pl {f : (Fin 5 → ℝ) → Fin 5 → ℝ} (h : ∀ p : W, (f p.1.1, p.1.2) ∈ W)
      (hf : ∀ s, IsPLOn f s) : IsPL (fun p : W => (⟨_, h p⟩ : W)) :=
    (isPL_iff_isPLOn (f' := fun q : (Fin 5 → ℝ) × V => (f q.1, q.2)) fun _ => rfl).2 fun x _ =>
      ⟨univ, Filter.univ_mem, ((hf univ).comp (isPLOn_continuousAffineMap
        (ContinuousLinearMap.fst ℝ (Fin 5 → ℝ) V).toContinuousAffineMap univ)
        (mapsTo_univ _ _)).prodMk (isPLOn_continuousAffineMap
        (ContinuousLinearMap.snd ℝ (Fin 5 → ℝ) V).toContinuousAffineMap univ)⟩
  have h₁ := mem (f := shear N) (fun _ => isFar_shear hN) fun _ => shear_eq_self hN
  have h₂ := mem (f := fun x => flip (shear N (flip x)))
    (fun _ h => isFar_flip.2 (isFar_shear hN (isFar_flip.2 h)))
    fun _ h => by rw [shear_eq_self hN (isFar_flip.not.2 h), flip_flip]
  have hp₁ := pl h₁ isPLOn_shear
  have hp₂ := pl h₂ fun s => (isPLOn_flip univ).comp ((isPLOn_shear univ).comp (isPLOn_flip s)
    (mapsTo_univ _ _)) (mapsTo_univ _ _)
  exact ⟨{
    toFun := _
    invFun := _
    left_inv := fun p => Subtype.ext (Prod.ext (by
      show flip (shear N (flip (shear N p.1.1))) = p.1.1
      rw [shear_flip_shear hN, flip_flip]) rfl)
    right_inv := fun p => Subtype.ext (Prod.ext (by
      show shear N (flip (shear N (flip p.1.1))) = p.1.1
      rw [shear_flip_shear hN, flip_flip]) rfl)
    continuous_toFun := hp₁.continuous
    continuous_invFun := hp₂.continuous
    isPL_toFun := hp₁
    isPL_invFun := hp₂ }, fun p => rfl⟩

end KirbySiebenmann
