/-
The cylinders on the links of a vertex that two complexes have in common.
-/
import Canon.Lemmas.DefectTQFT.Bord.StarEmbedding

/-!
# Links of a common vertex

Two complexes may have a common open part in which a vertex of the one is a vertex of the other.  A
half-open cylinder on the link of the one vertex is then embedded in the one on the link of the
other.

## Main definition and result

* `DefectTQFT.StratifiedComplex.IsLinkEmbedding`: such embeddings.
* `DefectTQFT.StratifiedComplex.exists_isLinkEmbedding`: there is one.
-/

open Set Topology EndProduct

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {K Q : StratifiedComplex L c} {Z : Type*}
  {f : Z → K.Space} {f' : Z → Q.Space} {v w : ℕ}

/-- The map `k` embeds the half-open cylinder on the link of `w` in the one on the link of `v` as
the common part of the two complexes asks: heights are proportional to distances from the vertex,
and the cylinder on the link of `v` lies in the common part. -/
structure IsLinkEmbedding (f : Z → K.Space) (f' : Z → Q.Space) (v w : ℕ)
    (k : (Q.link w).Space × Ioo (0 : ℝ) 2 → (K.link v).Space × Ioc (0 : ℝ) 1) : Prop where
  isOpenEmbedding : IsOpenEmbedding k
  isEndEmbedding : IsEndEmbedding (k ∘ inclusion)
  labelAt_eq : ∀ q, (K.link v).labelAt (k q).1 = (Q.link w).labelAt q.1
  exists_eq : ∃ a b : ℝ, 0 < a ∧ 2 * a < 1 ∧ 0 < b ∧ 2 * b < 1 ∧
    (∀ x : K.Space, 1 - 2 * b < x.1 v → x ∈ range f) ∧ ∀ q, ∃ z : Z,
      (f' z).1 = ray w (a * q.2) q.1.1 ∧ (f z).1 = ray v (b * (k q).2) (k q).1.1

/-- A common open part gives an embedding of the cylinders. -/
theorem exists_isLinkEmbedding [TopologicalSpace Z] (hf : IsOpenEmbedding f)
    (hf' : IsOpenEmbedding f') (hl : ∀ z, K.labelAt (f z) = Q.labelAt (f' z)) {z : Z}
    (hz : (f z).1 = Pi.single v 1) (hz' : (f' z).1 = Pi.single w 1) :
    ∃ k, IsLinkEmbedding f f' v w k := by
  have : Nonempty Z := ⟨z⟩
  let e := hf'.toOpenPartialHomeomorph f'
  have he (z) : e.symm (f' z) = z := e.left_inv trivial
  obtain ⟨r, hr, hr1, hV⟩ := exists_star_subset hz (hf.isOpen_range.mem_nhds ⟨z, rfl⟩)
  have hv : IsOpen {y : K.Space | 1 - r / 2 < y.1 v} :=
    isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)
  obtain ⟨b, hb, hb1, hU⟩ := exists_star_subset hz' ((hf'.isOpenMap _
    (hv.preimage hf.continuous)).mem_nhds ⟨z, by simp [hz, hr], rfl⟩)
  have hw : IsOpen {x : Q.Space | 1 - b < x.1 w} :=
    isOpen_lt continuous_const ((continuous_apply w).comp continuous_subtype_val)
  have hi : f' ∘ (fun x : {x : Q.Space | 1 - b < x.1 w} => e.symm x) = Subtype.val :=
    funext fun x => by
      obtain ⟨y, -, hy⟩ := hU x x.2
      rw [Function.comp_apply, ← hy, he]
  obtain ⟨k, hk, hj, hl', hkf, -⟩ := exists_isEndEmbedding (g := f ∘ e.symm) hz' (v' := v)
    (by rw [Function.comp_apply, he, hz]) (a := ⟨b / 2, by linarith, by linarith⟩)
    (b := ⟨b, hb.le, hb1.le⟩) (R := ⟨r / 2, by linarith, by linarith⟩)
    (f := Homeomorph.mulLeft₀ (b / 2) (half_pos hb).ne')
    (fun s t h => mul_lt_mul_of_pos_left h (half_pos hb)) (mul_zero _) (mul_one _)
    (div_mul_cancel₀ _ two_ne_zero) (Subtype.mk_lt_mk.2 (half_pos hr))
    (Subtype.mk_lt_mk.2 ((half_lt_self hr).trans hr1))
    (hf.comp (.of_comp _ hf' (hi.symm ▸ hw.isOpenEmbedding_subtypeVal)))
    (fun x hx => by
      obtain ⟨y, -, rfl⟩ := hU x hx
      rw [Function.comp_apply, he, hl])
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hU x hx
      rwa [Function.comp_apply, he])
  refine ⟨k, hk, hj, hl', b / 2, r / 2, half_pos hb, by linarith, half_pos hr,
    by linarith, fun x hx => hV x (by rwa [mul_div_cancel₀ _ two_ne_zero] at hx),
    fun q => ?_⟩
  have h1 : b / 2 * q.2 < b := by nlinarith [q.2.2.2]
  have h2 : 0 < b / 2 * q.2 := mul_pos (half_pos hb) q.2.2.1
  let t : unitInterval := ⟨b / 2 * q.2, h2.le, (h1.trans hb1).le⟩
  obtain ⟨y, -, hy⟩ := hU (rayPoint q.1 t) (by
    rw [rayPoint_apply_self]
    exact sub_lt_sub_left h1 1)
  have h3 := hkf q t rfl
  rw [Function.comp_apply, ← hy, he] at h3
  exact ⟨y, congrArg Subtype.val hy, congrArg Subtype.val h3⟩

end DefectTQFT.StratifiedComplex
