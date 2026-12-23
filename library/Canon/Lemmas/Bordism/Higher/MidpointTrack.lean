import Canon.Bordism.Higher.Gamma
import Canon.Lemmas.Bordism.ExtendedSimplex
import Canon.Lemmas.Bordism.Higher.HeightSlab

/-!
# Midpoint fibres of families of bordisms

The fibres of a family of bordisms cut along one direction over the midpoints of its intervals are
closed manifolds. Between them there are classes of bordisms: along lines in the simplex, where they
are classes of diffeomorphisms, and between two intervals, where they are classes of slabs.

## Main definitions

* `HigherBord.StablePBordTuple.midFibre p j s`: the fibre over the midpoint of the `j`-th interval.
* `HigherBord.StablePBordTuple.midPath p j s s'`: the track of such fibres along a line.
* `HigherBord.StablePBordTuple.midSlab p i j s`: the slab between two midpoints.

## Main results

* `HigherBord.StablePBordTuple.midPath_comp`: the classes along the sides of a triangle compose.
* `HigherBord.StablePBordTuple.midSlab_comp`: the classes of slabs between midpoints compose.
-/

open Set Function CategoryTheory
open scoped Manifold ContDiff

namespace HigherBord

open Unoriented.BordismB (ClosedManifold)

variable {k l : ℕ} {K : Fin 1 → ℕ}

/-- The point at time `t` of the line from `s` to `s'` in the extended simplex. -/
def simplexLine (s s' : ExtSimplex l) (t : ℝ) : ExtSimplex l :=
  ⟨(1 - t) • s.1 + t • s'.1, by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      s.2, s'.2]
    ring⟩

/-- A line starts at its first point. -/
@[simp] theorem simplexLine_zero (s s' : ExtSimplex l) : simplexLine s s' 0 = s :=
  Subtype.ext (by simp [simplexLine])

/-- A line ends at its second point. -/
@[simp] theorem simplexLine_one (s s' : ExtSimplex l) : simplexLine s s' 1 = s' :=
  Subtype.ext (by simp [simplexLine])

/-- Maps of extended simplices preserve lines. -/
theorem map_simplexLine {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (s s' : ExtSimplex m) (t : ℝ) :
    ExtSimplex.map f (simplexLine s s' t) =
      simplexLine (ExtSimplex.map f s) (ExtSimplex.map f s') t :=
  Subtype.ext (by simp [simplexLine, ExtSimplex.map])

namespace StablePBordTuple

variable (p : StablePBordTuple (1 + k) 1 1 K l)

/-- The midpoint of the `j`-th interval over a point of the simplex. -/
noncomputable def midHeight (j : Fin (K 0 + 1)) (s : ExtSimplex l) : ℝ :=
  ((p.1.1 0).a j s + (p.1.1 0).b j s) / 2

/-- The fibre over the midpoint of the `j`-th interval and a point of the simplex. -/
noncomputable def midFibre (j : Fin (K 0 + 1)) (s : ExtSimplex l) : Set (ℕ → ℝ) :=
  levelFibre (p.midHeight j s) s (p.1.2 0)

/-- The track of the midpoints of the `j`-th interval along the line from `s` to `s'`. -/
noncomputable def midPath (j : Fin (K 0 + 1)) (s s' : ExtSimplex l) : Set ((ℕ → ℝ) × ℝ) :=
  levelTrack (fun t => p.midHeight j (simplexLine s s' t)) (simplexLine s s') (p.1.2 0)

/-- The slab between the midpoints of two intervals over a point of the simplex. -/
noncomputable def midSlab (i j : Fin (K 0 + 1)) (s : ExtSimplex l) : Set ((ℕ → ℝ) × ℝ) :=
  heightSlab (p.midHeight i s) (p.midHeight j s) s (p.1.2 0)

/-- The midpoints lie in the box. -/
theorem midHeight_mem_box (j : Fin (K 0 + 1)) (s : ExtSimplex l) :
    (p.1.1 0).a 0 s < p.midHeight j s ∧ p.midHeight j s < (p.1.1 0).b (Fin.last (K 0)) s := by
  have h0 := (p.1.1 0).a_mono 0 j (Fin.zero_le _) s
  have h1 := (p.1.1 0).b_mono j (Fin.last _) (Fin.le_last _) s
  have h2 := (p.1.1 0).lt j s
  constructor <;> rw [midHeight] <;> linarith

/-- The midpoints lie inside their intervals. -/
theorem midHeight_mem_Ioo (j : Fin (K 0 + 1)) (s : ExtSimplex l) :
    (p.1.1 0).a j s < p.midHeight j s ∧ p.midHeight j s < (p.1.1 0).b j s := by
  have h2 := (p.1.1 0).lt j s
  constructor <;> rw [midHeight] <;> linarith

/-- The midpoints are cut. -/
theorem isCut_midHeight (j : Fin (K 0 + 1)) (s : ExtSimplex l) :
    (p.1.1 0).IsCut (p.midHeight j s) s :=
  ⟨j, (p.midHeight_mem_Ioo j s).1.le, (p.midHeight_mem_Ioo j s).2.le⟩

/-- The midpoints are ordered as the intervals. -/
theorem midHeight_mono {i j : Fin (K 0 + 1)} (hij : i ≤ j) (s : ExtSimplex l) :
    p.midHeight i s ≤ p.midHeight j s := by
  rw [midHeight, midHeight]
  linarith [(p.1.1 0).a_mono i j hij s, (p.1.1 0).b_mono i j hij s]

/-- The midpoints depend smoothly on the point of the simplex. -/
theorem contDiff_midHeight (j : Fin (K 0 + 1)) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → ExtSimplex l} (hq : ContDiff ℝ ∞ fun b => (q b).1) :
    ContDiff ℝ ∞ fun b => p.midHeight j (q b) :=
  ((((p.1.1 0).smooth_a j).comp_curve hq).add (((p.1.1 0).smooth_b j).comp_curve hq)).div_const 2

/-- The fibres over the midpoints are closed manifolds. -/
theorem exists_isStablyPlaced (j : Fin (K 0 + 1)) (s : ExtSimplex l) :
    ∃ (M : ClosedManifold k) (a : M.carrier → ℕ → ℝ), IsStablyPlaced (p.midFibre j s) a := by
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, hI, hM⟩ := hr 0
  rw [midFibre, ← hM]
  exact σ.exists_isStablyPlaced (hI ▸ p.midHeight_mem_box j s) (hI ▸ p.isCut_midHeight j s)

variable {M N P : ClosedManifold k}

/-- The track of the midpoints of an interval along a line has a class, which is an isomorphism. -/
theorem exists_midPath (j : Fin (K 0 + 1)) (s s' : ExtSimplex l) {a : M.carrier → ℕ → ℝ}
    (ha : IsStablyPlaced (p.midFibre j s) a) {b : N.carrier → ℕ → ℝ}
    (hb : IsStablyPlaced (p.midFibre j s') b) :
    ∃ f, IsStableSlab (p.midPath j s s') a b f ∧ IsIso f := by
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, hI, hM⟩ := hr 0
  have hq : ContDiff ℝ ∞ fun t => (simplexLine s s' t).1 := by
    show ContDiff ℝ ∞ fun t : ℝ => (1 - t) • s.1 + t • s'.1
    fun_prop
  rw [midFibre, ← hM] at ha hb
  have hbox : ∀ t ∈ Icc (0 : ℝ) 1, (σ.I 0).a 0 (simplexLine s s' t) <
      p.midHeight j (simplexLine s s' t) ∧ p.midHeight j (simplexLine s s' t) <
        (σ.I 0).b (Fin.last (K 0)) (simplexLine s s' t) := fun t _ => hI ▸ p.midHeight_mem_box j _
  have hcut : ∀ t ∈ Icc (0 : ℝ) 1, (σ.I 0).IsCut (p.midHeight j (simplexLine s s' t))
      (simplexLine s s' t) := fun t _ => hI ▸ p.isCut_midHeight j _
  have ha' : IsStablyPlaced (levelFibre (p.midHeight j (simplexLine s s' 0)) (simplexLine s s' 0)
      (Total.toInf '' σ.M)) a := by rwa [simplexLine_zero]
  have hb' : IsStablyPlaced (levelFibre (p.midHeight j (simplexLine s s' 1)) (simplexLine s s' 1)
      (Total.toInf '' σ.M)) b := by rwa [simplexLine_one]
  obtain ⟨f, hf⟩ := σ.exists_isStableSlab (p.contDiff_midHeight j hq) hq hbox
    (fun t ht => Or.inl (hcut t ht)) ha' hb'
  obtain ⟨φ, rfl⟩ := σ.exists_diffeo_of_cut (p.contDiff_midHeight j hq) hq hbox hcut ha' hb' hf
  exact ⟨_, by rwa [midPath, ← hM], Unoriented.BordismB.isIso_mk_ofDiffeo φ⟩

/-- Moving between two midpoints, a height stays in the box. -/
theorem between_mem_box (i j : Fin (K 0 + 1)) (s : ExtSimplex l) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (p.1.1 0).a 0 s < (p.midHeight j s - p.midHeight i s) * t + p.midHeight i s ∧
      (p.midHeight j s - p.midHeight i s) * t + p.midHeight i s <
        (p.1.1 0).b (Fin.last (K 0)) s := by
  have hi := p.midHeight_mem_box i s
  have hj := p.midHeight_mem_box j s
  have h1 : (p.midHeight j s - p.midHeight i s) * t + p.midHeight i s =
      t * p.midHeight j s + (1 - t) * p.midHeight i s := by ring
  rw [h1]
  rcases ht.1.eq_or_lt with rfl | h0
  · simpa using hi
  · constructor
    · nlinarith [mul_le_mul_of_nonneg_left hi.1.le (sub_nonneg.2 ht.2),
        mul_lt_mul_of_pos_left hj.1 h0]
    · nlinarith [mul_le_mul_of_nonneg_left hi.2.le (sub_nonneg.2 ht.2),
        mul_lt_mul_of_pos_left hj.2 h0]

/-- Moving between two midpoints, a height is cut or moves. -/
theorem between_isCut (i j : Fin (K 0 + 1)) (s : ExtSimplex l) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (p.1.1 0).IsCut ((p.midHeight j s - p.midHeight i s) * t + p.midHeight i s) s ∨
      t ∈ Ioo (0 : ℝ) 1 ∧ p.midHeight j s - p.midHeight i s ≠ 0 := by
  by_cases h : p.midHeight j s - p.midHeight i s = 0
  · left
    rw [h, zero_mul, zero_add]
    exact p.isCut_midHeight i s
  rcases ht.1.eq_or_lt with rfl | h0
  · left
    rw [mul_zero, zero_add]
    exact p.isCut_midHeight i s
  rcases ht.2.eq_or_lt with rfl | h1
  · left
    rw [mul_one, sub_add_cancel]
    exact p.isCut_midHeight j s
  exact Or.inr ⟨⟨h0, h1⟩, h⟩

/-- The slab between two midpoints has a class. -/
theorem exists_midSlab (i j : Fin (K 0 + 1)) (s : ExtSimplex l) {a : M.carrier → ℕ → ℝ}
    (ha : IsStablyPlaced (p.midFibre i s) a) {b : N.carrier → ℕ → ℝ}
    (hb : IsStablyPlaced (p.midFibre j s) b) : ∃ f, IsStableSlab (p.midSlab i j s) a b f := by
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, hI, hM⟩ := hr 0
  rw [midFibre, ← hM] at ha hb
  rw [midSlab, ← hM]
  refine σ.exists_isStableSlab (by fun_prop) contDiff_const
    (fun t ht => hI ▸ p.between_mem_box i j s ht) (fun t ht => ?_) (by rwa [mul_zero, zero_add])
    (by rwa [mul_one, sub_add_cancel])
  have hd : HasDerivAt (fun t => (p.midHeight j s - p.midHeight i s) * t + p.midHeight i s)
      (p.midHeight j s - p.midHeight i s) t := by
    simpa using ((hasDerivAt_id t).const_mul (p.midHeight j s - p.midHeight i s)).add_const
      (p.midHeight i s)
  rcases p.between_isCut i j s ht with h | ⟨h, h'⟩
  · exact Or.inl (hI ▸ h)
  · refine Or.inr ⟨h, ?_, by simp⟩
    rwa [fderiv_apply_one_eq_deriv, hd.deriv]

/-- The class of the slab from a midpoint to itself is the identity. -/
theorem midSlab_self (i : Fin (K 0 + 1)) (s : ExtSimplex l) {a : M.carrier → ℕ → ℝ}
    (ha : IsStablyPlaced (p.midFibre i s) a) : IsStableSlab (p.midSlab i i s) a a (𝟙 M) := by
  rw [midSlab, heightSlab_self]
  exact ha.isStableSlab_id

/-- **Slabs between midpoints compose.** -/
theorem midSlab_comp {i j m : Fin (K 0 + 1)} (hij : i ≤ j) (hjm : j ≤ m) (s : ExtSimplex l)
    {a : M.carrier → ℕ → ℝ} (ha : IsStablyPlaced (p.midFibre i s) a) {b : N.carrier → ℕ → ℝ}
    (hb : IsStablyPlaced (p.midFibre j s) b) {c : P.carrier → ℕ → ℝ}
    (hc : IsStablyPlaced (p.midFibre m s) c) {f : M ⟶ N} (hf : IsStableSlab (p.midSlab i j s) a b f)
    {g : N ⟶ P} (hg : IsStableSlab (p.midSlab j m s) b c g) :
    IsStableSlab (p.midSlab i m s) a c (f ≫ g) := by
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, hI, hM⟩ := hr 0
  rw [midFibre, ← hM] at ha hb hc
  rw [midSlab, ← hM] at hf hg ⊢
  exact σ.heightSlab_comp s (p.midHeight_mono hij s) (p.midHeight_mono hjm s)
    (hI ▸ (p.midHeight_mem_box i s).1) (hI ▸ (p.midHeight_mem_box m s).2)
    (hI ▸ p.isCut_midHeight i s) (i := j) (hI ▸ (p.midHeight_mem_Ioo j s).1)
    (hI ▸ (p.midHeight_mem_Ioo j s).2) (hI ▸ p.isCut_midHeight m s) ha hb hc hf hg

/-- **The classes along the sides of a triangle compose.** -/
theorem midPath_comp (j : Fin (K 0 + 1)) (s₀ s₁ s₂ : ExtSimplex l)
    {a : M.carrier → ℕ → ℝ} (ha : IsStablyPlaced (p.midFibre j s₀) a) {b : N.carrier → ℕ → ℝ}
    (hb : IsStablyPlaced (p.midFibre j s₁) b) {c : P.carrier → ℕ → ℝ}
    (hc : IsStablyPlaced (p.midFibre j s₂) c) {f : M ⟶ N}
    (hf : IsStableSlab (p.midPath j s₀ s₁) a b f) {g : N ⟶ P}
    (hg : IsStableSlab (p.midPath j s₁ s₂) b c g) {h : M ⟶ P}
    (hh : IsStableSlab (p.midPath j s₀ s₂) a c h) : f ≫ g = h := by
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, hI, hM⟩ := hr 0
  have h1 := ha.isStableSlab_id
  rw [midFibre, ← hM] at ha hb hc
  rw [midPath, ← hM] at hf hg hh
  have hq : ContDiff ℝ ∞ fun b : ℝ × ℝ => (simplexLine s₀ (simplexLine s₁ s₂ b.2) b.1).1 := by
    show ContDiff ℝ ∞ fun b : ℝ × ℝ =>
      (1 - b.1) • s₀.1 + b.1 • ((1 - b.2) • s₁.1 + b.2 • s₂.1)
    fun_prop
  refine (σ.comp_eq_comp_of_square (h := fun b =>
    p.midHeight j (simplexLine s₀ (simplexLine s₁ s₂ b.2) b.1))
    (q := fun b => simplexLine s₀ (simplexLine s₁ s₂ b.2) b.1) (p.contDiff_midHeight j hq) hq
    (fun b _ _ => hI ▸ p.midHeight_mem_box j _) (fun b _ _ => Or.inl (hI ▸ p.isCut_midHeight j _))
    (a₀ := a) (b₀ := b) (a₁ := a) (b₁ := c) ?_ ?_ ?_ ?_ (f₀ := f) ?_ (f₁ := h) ?_ (g₀ := 𝟙 M) ?_
    (g₁ := g) ?_).trans (Category.id_comp h)
  all_goals simp only [simplexLine_zero, simplexLine_one]
  · exact ha
  · exact hb
  · exact ha
  · exact hc
  · exact hf
  · exact hh
  · rwa [midFibre, ← hM] at h1
  · exact hg

/-- **Slabs and lines form commuting squares.** -/
theorem midSlab_midPath (i j : Fin (K 0 + 1)) (s s' : ExtSimplex l) {M' N' : ClosedManifold k}
    {a : M.carrier → ℕ → ℝ} (ha : IsStablyPlaced (p.midFibre i s) a) {b : N.carrier → ℕ → ℝ}
    (hb : IsStablyPlaced (p.midFibre j s) b) {a' : M'.carrier → ℕ → ℝ}
    (ha' : IsStablyPlaced (p.midFibre i s') a') {b' : N'.carrier → ℕ → ℝ}
    (hb' : IsStablyPlaced (p.midFibre j s') b') {f : M ⟶ N}
    (hf : IsStableSlab (p.midSlab i j s) a b f) {g : N ⟶ N'}
    (hg : IsStableSlab (p.midPath j s s') b b' g) {g' : M ⟶ M'}
    (hg' : IsStableSlab (p.midPath i s s') a a' g') {f' : M' ⟶ N'}
    (hf' : IsStableSlab (p.midSlab i j s') a' b' f') : f ≫ g = g' ≫ f' := by
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, hI, hM⟩ := hr 0
  rw [midFibre, ← hM] at ha hb ha' hb'
  rw [midPath, ← hM] at hg hg'
  rw [midSlab, ← hM] at hf hf'
  have hq : ContDiff ℝ ∞ fun b : ℝ × ℝ => (simplexLine s s' b.2).1 := by
    show ContDiff ℝ ∞ fun b : ℝ × ℝ => (1 - b.2) • s.1 + b.2 • s'.1
    fun_prop
  have hi := p.contDiff_midHeight i hq
  have hj := p.contDiff_midHeight j hq
  refine σ.comp_eq_comp_of_square (h := fun b => (p.midHeight j (simplexLine s s' b.2) -
    p.midHeight i (simplexLine s s' b.2)) * b.1 + p.midHeight i (simplexLine s s' b.2))
    (q := fun b => simplexLine s s' b.2) (((hj.sub hi).mul contDiff_fst).add hi) hq
    (fun b hb _ => hI ▸ p.between_mem_box i j _ hb) (fun b hb _ => ?_)
    (a₀ := a) (b₀ := b) (a₁ := a') (b₁ := b') ?_ ?_ ?_ ?_ (f₀ := f) ?_ (f₁ := f') ?_ (g₀ := g') ?_
    (g₁ := g) ?_
  · rcases p.between_isCut i j (simplexLine s s' b.2) hb with h | ⟨h, h'⟩
    · exact Or.inl (hI ▸ h)
    have hl : HasDerivAt (fun t : ℝ => (t, b.2)) ((1 : ℝ), (0 : ℝ)) b.1 :=
      (hasDerivAt_id b.1).prodMk (hasDerivAt_const b.1 b.2)
    have h1 := ((((hj.sub hi).mul contDiff_fst).add hi).differentiable (by simp)
      b).hasFDerivAt.comp_hasDerivAt b.1 hl
    have h2 := (((hasDerivAt_id b.1).const_mul (p.midHeight j (simplexLine s s' b.2) -
      p.midHeight i (simplexLine s s' b.2))).add_const (p.midHeight i (simplexLine s s' b.2)))
    have h3 := (hq.differentiable (by simp) b).hasFDerivAt.comp_hasDerivAt b.1 hl
    have h4 : HasDerivAt ((fun b : ℝ × ℝ => (simplexLine s s' b.2).1) ∘ fun t => (t, b.2)) 0 b.1 :=
      hasDerivAt_const b.1 (simplexLine s s' b.2).1
    refine Or.inr ⟨h, ?_, h3.unique h4⟩
    rw [mul_one] at h2
    exact (h1.unique h2).trans_ne h'
  all_goals simp only [simplexLine_zero, simplexLine_one, mul_zero, zero_add, mul_one,
    sub_add_cancel]
  · exact ha
  · exact hb
  · exact ha'
  · exact hb'
  · exact hf
  · exact hf'
  · exact hg'
  · exact hg

/-- The midpoint fibres of a face are midpoint fibres. -/
theorem midFibre_spatial {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (j : Fin (K 0 + 1))
    (s : ExtSimplex m) : (p.spatial f).midFibre j s = p.midFibre j (ExtSimplex.map f s) :=
  rfl

/-- The slabs of a face are slabs. -/
theorem midSlab_spatial {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (i j : Fin (K 0 + 1))
    (s : ExtSimplex m) : (p.spatial f).midSlab i j s = p.midSlab i j (ExtSimplex.map f s) :=
  rfl

/-- The tracks of midpoints of a face are tracks of midpoints. -/
theorem midPath_spatial {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (j : Fin (K 0 + 1))
    (s s' : ExtSimplex m) : (p.spatial f).midPath j s s' =
      p.midPath j (ExtSimplex.map f s) (ExtSimplex.map f s') := by
  refine Set.ext fun y => ?_
  show (y.1, (fun _ => p.midHeight j (ExtSimplex.map f (simplexLine s s' y.2))),
    ExtSimplex.map f (simplexLine s s' y.2)) ∈ p.1.2 0 ↔ _
  rw [map_simplexLine]
  rfl

variable {K' : Fin 1 → ℕ} (g : ∀ i : Fin 1, Fin (K' i + 1) →o Fin (K i + 1))

/-- The midpoint fibres of selected intervals are midpoint fibres. -/
theorem midFibre_reindex (j : Fin (K' 0 + 1)) (s : ExtSimplex l) :
    (p.reindex g).midFibre j s = p.midFibre (g 0 j) s :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun i => by
    rw [Subsingleton.elim i 0]
    exact (p.reindex g).midHeight_mem_box j s⟩⟩

/-- The tracks of midpoints of selected intervals are tracks of midpoints. -/
theorem midPath_reindex (j : Fin (K' 0 + 1)) (s s' : ExtSimplex l) :
    (p.reindex g).midPath j s s' = p.midPath (g 0 j) s s' :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun i => by
    rw [Subsingleton.elim i 0]
    exact (p.reindex g).midHeight_mem_box j _⟩⟩

/-- The slabs between midpoints of selected intervals are slabs between midpoints. -/
theorem isStableSlab_midSlab_reindex (i j : Fin (K' 0 + 1)) (s : ExtSimplex l)
    {a : M.carrier → ℕ → ℝ} {b : N.carrier → ℕ → ℝ} {f : M ⟶ N} :
    IsStableSlab ((p.reindex g).midSlab i j s) a b f ↔
      IsStableSlab (p.midSlab (g 0 i) (g 0 j) s) a b f := by
  refine isStableSlab_congr fun y hy => Iff.intro (fun h => h.1) fun h => And.intro h fun m => ?_
  rw [Subsingleton.elim m 0]
  exact (p.reindex g).between_mem_box i j s hy

end StablePBordTuple

end HigherBord
