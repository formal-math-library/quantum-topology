/-
The coloured points of a framed curve.
-/
import Canon.RibbonGraph.Family
import Canon.RibbonGraph.InManifold

/-!
# The coloured points of a framed curve

The part of a figure that one framed, coloured curve gives, and how it behaves under maps of space
and under changes of the framing in its class.

## Main definitions

* `RibbonGraphB.ribbonSet`: the points.
-/

open Set
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} {γ γ' : ℝ → ℝ × ℝ × ℝ} {ν ν' : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} {d : ℝ} {X : C}

/-- The coloured points of the curve `γ` framed by `ν`, over the times `I`, directed by the sign
of `d`. -/
def ribbonSet (γ ν : ℝ → ℝ × ℝ × ℝ) (d : ℝ) (X : C) (I : Set ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ t ∈ I, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = (γ t, (a * d) • deriv γ t, b • ν t + c • deriv γ t, X)}

theorem fst_mem_of_mem_ribbonSet {z} (h : z ∈ ribbonSet γ ν d X I) : z.1 ∈ γ '' I := by
  obtain ⟨t, ht, a, -, b, -, c, rfl⟩ := h
  exact mem_image_of_mem γ ht

theorem ribbonSet_union {J : Set ℝ} :
    ribbonSet γ ν d X (I ∪ J) = ribbonSet γ ν d X I ∪ ribbonSet γ ν d X J := by
  ext z
  constructor
  · rintro ⟨t, ht | ht, h⟩
    exacts [Or.inl ⟨t, ht, h⟩, Or.inr ⟨t, ht, h⟩]
  · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    exacts [⟨t, Or.inl ht, h⟩, ⟨t, Or.inr ht, h⟩]

theorem mem_ribbonSet_of_eq {γ' ν' : ℝ → ℝ × ℝ × ℝ} {d' k : ℝ} {J : Set ℝ} {t t' : ℝ}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (ht : t' ∈ J) (hp : γ' t' = γ t) (hk : 0 < k * d * d') (hd' : d' ^ 2 = 1)
    (hv : deriv γ t = k • deriv γ' t') {b' c' : ℝ} (hb' : 0 < b')
    (hn : ν t = b' • ν' t' + c' • deriv γ' t') {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz : z = (γ t, (a * d) • deriv γ t, b • ν t + c • deriv γ t, X)) :
    z ∈ ribbonSet γ' ν' d' X J := by
  refine ⟨t', ht, a * (k * d * d'), mul_pos ha hk, b * b', mul_pos hb hb', b * c' + c * k, ?_⟩
  subst hz
  refine Prod.ext hp.symm (Prod.ext ?_ (Prod.ext ?_ rfl))
  · dsimp only
    rw [hv, smul_smul]
    congr 1
    linear_combination -(a * d * k) * hd'
  · dsimp only
    rw [hv, hn]
    simp only [smul_add, smul_smul, add_smul]
    abel

/-- Two curves with the same germs up to the parameter and the class of the framing give the same
points. -/
theorem ribbonSet_congr (h : ∀ t ∈ I, γ =ᶠ[𝓝 t] γ')
    (hν : ∀ t ∈ I, ∃ b > (0 : ℝ), ∃ c : ℝ, ν t = b • ν' t + c • deriv γ' t) :
    ribbonSet γ ν d X I = ribbonSet γ' ν' d X I := by
  ext z
  constructor
  · rintro ⟨t, ht, a, ha, b, hb, c, rfl⟩
    obtain ⟨b', hb', c', e⟩ := hν t ht
    refine ⟨t, ht, a, ha, b * b', mul_pos hb hb', b * c' + c, ?_⟩
    rw [(h t ht).self_of_nhds, (h t ht).deriv_eq, e]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    simp only [smul_add, smul_smul, add_smul]
    abel
  · rintro ⟨t, ht, a, ha, b, hb, c, rfl⟩
    obtain ⟨b', hb', c', e⟩ := hν t ht
    refine ⟨t, ht, a, ha, b / b', div_pos hb hb', c - b / b' * c', ?_⟩
    rw [(h t ht).self_of_nhds, (h t ht).deriv_eq, e]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    simp only [smul_add, smul_smul, sub_smul, div_mul_cancel₀ _ hb'.ne']
    abel

theorem ribbonSet_singleton_eq {γ' ν' : ℝ → ℝ × ℝ × ℝ} {d' k : ℝ} {t t' : ℝ}
    (hp : γ' t' = γ t) (hk : 0 < k * d * d') (hd : d ^ 2 = 1) (hd' : d' ^ 2 = 1)
    (hv : deriv γ t = k • deriv γ' t') {b : ℝ} (hb : 0 < b) (hn : ν t = b • ν' t') :
    ribbonSet γ ν d X {t} = ribbonSet γ' ν' d' X {t'} := by
  have hk0 : k ≠ 0 := fun h => by simp [h] at hk
  ext z
  constructor
  · rintro ⟨u, rfl, a, ha, b₁, hb₁, c, rfl⟩
    exact mem_ribbonSet_of_eq (J := {t'}) (mem_singleton t') hp hk hd' hv hb (c' := 0)
      (by simp [hn]) ha hb₁ rfl
  · rintro ⟨u, rfl, a, ha, b₁, hb₁, c, rfl⟩
    refine mem_ribbonSet_of_eq (J := {t}) (k := k⁻¹) (mem_singleton t) hp.symm ?_ hd ?_
      (inv_pos.2 hb) (c' := 0) (by simp [hn, smul_smul, inv_mul_cancel₀ hb.ne']) ha hb₁ rfl
    · rw [mul_assoc] at hk ⊢
      rw [mul_comm d' d, ← mul_pos_iff_of_pos_left (mul_self_pos.2 hk0), ← mul_assoc,
        mul_assoc k k k⁻¹, mul_inv_cancel₀ hk0, mul_one]
      exact hk
    · rw [hv, smul_smul, inv_mul_cancel₀ hk0, one_smul]

section Maps

variable {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The image of the points under a map of space. -/
theorem image_ribbonSet (hγ : ∀ t ∈ I, DifferentiableAt ℝ γ t)
    (hg : ∀ t ∈ I, DifferentiableAt ℝ g (γ t)) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
        (g z.1, fderiv ℝ g z.1 z.2.1, fderiv ℝ g z.1 z.2.2.1, z.2.2.2)) '' ribbonSet γ ν d X I =
      ribbonSet (g ∘ γ) (fun t => fderiv ℝ g (γ t) (ν t)) d X I := by
  have hd : ∀ t ∈ I, deriv (g ∘ γ) t = fderiv ℝ g (γ t) (deriv γ t) := fun t ht =>
    ((hg t ht).hasFDerivAt.comp_hasDerivAt t (hγ t ht).hasDerivAt).deriv
  ext z
  constructor
  · rintro ⟨-, ⟨t, ht, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨t, ht, a, ha, b, hb, c, by simp [hd t ht, map_add, map_smul]⟩
  · rintro ⟨t, ht, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨t, ht, a, ha, b, hb, c, rfl⟩, by simp [hd t ht, map_add, map_smul]⟩

/-- Points of curves with germs carried by a map of space. -/
theorem image_ribbonSet_of_eventuallyEq {g g' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ t ∈ I, DifferentiableAt ℝ γ t) (h : ∀ t ∈ I, g =ᶠ[𝓝 (γ t)] g')
    (hg : ∀ t ∈ I, DifferentiableAt ℝ g' (γ t)) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
        (g z.1, fderiv ℝ g z.1 z.2.1, fderiv ℝ g z.1 z.2.2.1, z.2.2.2)) '' ribbonSet γ ν d X I =
      ribbonSet (g' ∘ γ) (fun t => fderiv ℝ g' (γ t) (ν t)) d X I := by
  rw [← image_ribbonSet hγ hg]
  refine image_congr fun z hz => ?_
  obtain ⟨t, ht, e⟩ := fst_mem_of_mem_ribbonSet hz
  have h' := h t ht
  rw [e] at h'
  simp only [h'.self_of_nhds, h'.fderiv_eq]

end Maps

/-- The ribbons of a diagram given by its data. -/
theorem strandFigure_of_shape [CategoryTheory.Category.{v} C] [CategoryTheory.MonoidalCategory C]
    [CategoryTheory.RightRigidCategory C] {A B : Boundary C} {D : Diagram A B} {Γ : RibbonGraphB}
    {col : Γ.Colouring C} {σ ρ : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ}
    {π : Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ} (h : D.shape = Shape.mk Γ col σ ρ π) :
    D.strandFigure =
        ⋃ r, ribbonSet (σ r) (ρ r) (outward (Γ.dir r)) (col.ribbon r) (Icc 0 1) ∧
      D.couponFigure = range fun c =>
        (unitSquare.domRestrict (π c), CategoryTheory.Arrow.mk (col.coupon c)) := by
  cases D
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  simp only [heq_eq_eq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  refine ⟨?_, rfl⟩
  ext z
  simp [Diagram.strandFigure, ribbonSet]

end RibbonGraphB

end
