import Canon.Lemmas.DefectTQFT.Gray.Cells.Basic
import Canon.Lemmas.DefectTQFT.Gray.Engine.Flat
import Canon.Lemmas.DefectTQFT.Gray.Rigid.Alexander

/-!
# Switches between maps of diagrams

Two piecewise affine homeomorphisms of the plane, the identity outside a square, are the lower
and the upper part of a homeomorphism of space that keeps the heights and is the identity outside
the prism over the square. A map of diagrams conjugated by a contraction of the square that the
diagrams do not see is a map of diagrams supported in the smaller square.

## Main results

* `DefectTQFT.exists_switch`, `DefectTQFT.switch_square_iff`, `DefectTQFT.switch_cube_iff`.
* `DefectTQFT.IsDiagramMap.exists_conj`.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

/-- The prism over a piecewise affine map is piecewise affine. -/
theorem isPiecewiseAffine_prismMap {θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hθ : IsPiecewiseAffine θ) :
    IsPiecewiseAffine (prismMap θ) := by
  have h := hθ.comp (f := fun q : Fin 3 → ℝ => (q 0, q 1))
    ((IsPiecewiseAffine.id.apply 0).prodMk (IsPiecewiseAffine.id.apply 1))
  refine IsPiecewiseAffine.pi fun i => ?_
  fin_cases i
  exacts [IsPiecewiseAffine.fst.comp h, IsPiecewiseAffine.snd.comp h,
    IsPiecewiseAffine.id.apply 2]

/-- A map is piecewise affine if the prism over it is. -/
theorem isPiecewiseAffine_of_prismMap {θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hθ : IsPiecewiseAffine (prismMap θ)) : IsPiecewiseAffine θ := by
  have h : IsPiecewiseAffine fun p : ℝ × ℝ => ![p.1, p.2, 0] :=
    IsPiecewiseAffine.pi fun i => by
      fin_cases i
      exacts [IsPiecewiseAffine.fst, IsPiecewiseAffine.snd, IsPiecewiseAffine.const 0]
  exact ((hθ.comp h).apply 0).prodMk ((hθ.comp h).apply 1)

variable {a b c : ℝ}

/-- Two maps of the plane, the identity outside a square, below and above a slab. -/
theorem exists_switch {φ φ' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hφ : IsPiecewiseAffine φ)
    (hφs : IsPiecewiseAffine φ.symm) (hφ' : IsPiecewiseAffine φ')
    (hφs' : IsPiecewiseAffine φ'.symm)
    (hfix : ∀ p : ℝ × ℝ, p.1 ∉ Ioo c (1 - c) ∨ p.2 ∉ Ioo c (1 - c) → φ p = p)
    (hfix' : ∀ p : ℝ × ℝ, p.1 ∉ Ioo c (1 - c) ∨ p.2 ∉ Ioo c (1 - c) → φ' p = p)
    (hc : c < 1 / 2) (hab : a < b) :
    ∃ T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsPiecewiseAffine T ∧ IsPiecewiseAffine T.symm ∧
      (∀ q, T q 2 = q 2) ∧ (∀ q, q 2 ≤ a → T q = prismMap φ q) ∧
      (∀ q, b ≤ q 2 → T q = prismMap φ' q) ∧
      ∀ q, q 0 ∉ Ioo c (1 - c) ∨ q 1 ∉ Ioo c (1 - c) → T q = q := by
  set χ := φ.symm.trans φ' with hχ
  have hχfix : ∀ p : ℝ × ℝ, p.1 ∉ Ioo c (1 - c) ∨ p.2 ∉ Ioo c (1 - c) → χ p = p := fun p hp => by
    show φ' (φ.symm p) = p
    rw [φ.symm_apply_eq.2 (hfix p hp).symm, hfix' p hp]
  obtain ⟨A, hA, hA', htime, hlo, hhi, hout⟩ := exists_alexanderTrack χ (hφ'.comp hφs)
    (hφ.comp hφs') ((isCompact_Icc (a := c) (b := 1 - c)).prod isCompact_Icc)
    ((convex_Icc c (1 - c)).prod (convex_Icc c (1 - c)))
    ⟨(c, c), ⟨⟨le_rfl, by linarith⟩, le_rfl, by linarith⟩⟩
    (fun p hp => hχfix p ((not_and_or.1 hp).imp (fun h h' => h (Ioo_subset_Icc_self h'))
      fun h h' => h (Ioo_subset_Icc_self h')))
  have hne : b - a ≠ 0 := (sub_pos.2 hab).ne'
  let J : (Fin 3 → ℝ) ≃ₜ (ℝ × ℝ) × ℝ :=
    { toFun := fun q => ((q 0, q 1), (b - a)⁻¹ * (q 2 - a))
      invFun := fun z => ![z.1.1, z.1.2, a + (b - a) * z.2]
      left_inv := fun q => by funext i; fin_cases i <;> simp [hne]
      right_inv := fun z => by simp [hne]
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop }
  have hJ : IsPiecewiseAffine J :=
    ((IsPiecewiseAffine.id.apply 0).prodMk (IsPiecewiseAffine.id.apply 1)).prodMk
      (((IsPiecewiseAffine.id.apply 2).sub (IsPiecewiseAffine.const a)).const_mul _)
  have hJ' : IsPiecewiseAffine J.symm := IsPiecewiseAffine.pi fun i => by
    fin_cases i
    exacts [IsPiecewiseAffine.fst.comp IsPiecewiseAffine.fst,
      IsPiecewiseAffine.snd.comp IsPiecewiseAffine.fst,
      (IsPiecewiseAffine.const a).add (IsPiecewiseAffine.snd.const_mul _)]
  have hside : ∀ p : ℝ × ℝ, p.1 ∉ Ioo c (1 - c) ∨ p.2 ∉ Ioo c (1 - c) → ∀ s,
      A (p, s) = (p, s) := fun p hp s => by
    have hcl : IsClosed {x : ℝ × ℝ | A (x, s) = (x, s)} :=
      isClosed_eq (A.continuous.comp (Continuous.prodMk_left s))
        (Continuous.prodMk_left s)
    refine closure_minimal (s := (Icc c (1 - c) ×ˢ Icc c (1 - c))ᶜ)
      (fun x hx => hout x hx s) hcl ?_
    rw [closure_compl, interior_prod_eq, interior_Icc]
    exact fun h => hp.elim (fun h' => h' h.1) fun h' => h' h.2
  refine ⟨(prismMap φ).trans (J.trans (A.trans J.symm)),
    hJ'.comp (hA.comp (hJ.comp (isPiecewiseAffine_prismMap hφ))),
    (isPiecewiseAffine_prismMap (θ := φ.symm) hφs).comp (hJ'.comp (hA'.comp hJ)),
    fun q => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · simp [J, htime, prismMap, hne]
  · show J.symm (A (J (prismMap φ q))) = _
    rw [show J (prismMap φ q) = (φ (q 0, q 1), (b - a)⁻¹ * (q 2 - a)) by simp [J, prismMap],
      hlo _ _ (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (sub_pos.2 hab).le) (by linarith))]
    simp [J, prismMap, hne]
  · show J.symm (A (J (prismMap φ q))) = _
    rw [show J (prismMap φ q) = (φ (q 0, q 1), (b - a)⁻¹ * (q 2 - a)) by simp [J, prismMap],
      hhi _ _ ((inv_mul_cancel₀ hne).ge.trans
        (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 (sub_pos.2 hab).le)))]
    simp [J, prismMap, hne, hχ]
  · show J.symm (A (J (prismMap φ q))) = _
    rw [show J (prismMap φ q) = (φ (q 0, q 1), (b - a)⁻¹ * (q 2 - a)) by simp [J, prismMap],
      hfix (q 0, q 1) hq, hside (q 0, q 1) hq]
    funext i; fin_cases i <;> simp [J, hne]

variable {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
  (hfix : ∀ q, q 0 ∉ Ioo c (1 - c) ∨ q 1 ∉ Ioo c (1 - c) → T q = q)

include hfix in
/-- A switch keeps the open square. -/
theorem switch_square_iff (q : Fin 3 → ℝ) :
    (T q 0 ∈ Ioo c (1 - c) ∧ T q 1 ∈ Ioo c (1 - c)) ↔
      (q 0 ∈ Ioo c (1 - c) ∧ q 1 ∈ Ioo c (1 - c)) := by
  constructor
  · intro h
    by_contra hn
    rw [hfix q (not_and_or.1 hn)] at h
    exact hn h
  · intro h
    by_contra hn
    rw [T.injective (hfix (T q) (not_and_or.1 hn))] at hn
    exact hn h

include hfix in
/-- A switch keeps the cube. -/
theorem switch_cube_iff (hlev : ∀ q, T q 2 = q 2) (hc : 0 ≤ c) (q : Fin 3 → ℝ) :
    (∀ i, T q i ∈ Icc (0 : ℝ) 1) ↔ ∀ i, q i ∈ Icc (0 : ℝ) 1 := by
  by_cases h : q 0 ∈ Ioo c (1 - c) ∧ q 1 ∈ Ioo c (1 - c)
  swap
  · rw [hfix q (not_and_or.1 h)]
  have h' := (switch_square_iff hfix q).2 h
  have key : ∀ x ∈ Ioo c (1 - c), x ∈ Icc (0 : ℝ) 1 :=
    fun x hx => ⟨hc.trans hx.1.le, hx.2.le.trans (by linarith)⟩
  refine forall_congr' fun i => ?_
  fin_cases i
  exacts [iff_of_true (key _ h'.1) (key _ h.1), iff_of_true (key _ h'.2) (key _ h.2),
    iff_of_eq (congrArg (· ∈ Icc (0 : ℝ) 1) (hlev q))]

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {u v : A.data.D3}
  {f g f' g' : SurfaceWord A.data u v} {X : FoldedSequence f g} {X₀ : FoldedSequence f' g'}

/-- A map of diagrams conjugated by a contraction that neither diagram sees. -/
theorem IsDiagramMap.exists_conj {θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (h : IsDiagramMap θ X X₀)
    {k : ℝ → ℝ} (hk : IsPiecewiseAffine k) (hm : StrictMono k) (hs : Function.Surjective k)
    (h0 : 0 ≤ k 0) (h1 : k 1 ≤ 1)
    (hX : ∀ x y, X.drawing FoldedLabel.glyph (k x) (k y) = X.drawing FoldedLabel.glyph x y)
    (hX₀ : ∀ x y, X₀.drawing FoldedLabel.glyph (k x) (k y) = X₀.drawing FoldedLabel.glyph x y)
    (htX : IsTame univ (productMark FoldedLabel.glyph X) (fun _ => []) 0)
    (htX₀ : IsTame univ (productMark FoldedLabel.glyph X₀) (fun _ => []) 0) :
    ∃ θ' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), IsDiagramMap θ' X X₀ ∧
      (∀ p : ℝ × ℝ, p.1 ∉ Ioo (k 0) (k 1) ∨ p.2 ∉ Ioo (k 0) (k 1) → θ' p = p) ∧
      ∀ x y, θ' (k x, k y) = (k (θ (x, y)).1, k (θ (x, y)).2) := by
  let e : ℝ ≃ₜ ℝ := (hm.orderIsoOfSurjective k hs).toHomeomorph
  let σ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := e.prodCongr e
  set θ' := σ.symm.trans (θ.trans σ) with hθ'
  have hθ'k : ∀ x y, θ' (k x, k y) = (k (θ (x, y)).1, k (θ (x, y)).2) := fun x y => by
    show σ (θ (σ.symm (σ (x, y)))) = _
    rw [σ.symm_apply_apply]; rfl
  have hout : ∀ p : ℝ × ℝ, p.1 ∉ Ioo (k 0) (k 1) ∨ p.2 ∉ Ioo (k 0) (k 1) → θ' p = p := by
    rintro ⟨x, y⟩ hp
    obtain ⟨x, rfl⟩ := hs x
    obtain ⟨y, rfl⟩ := hs y
    simp only [mem_Ioo, hm.lt_iff_lt] at hp
    rw [hθ'k, h.outside (x, y) hp]
  refine ⟨θ', ⟨fun p hp => hout p (hp.imp (fun h' h'' => h' ⟨h0.trans_lt h''.1, h''.2.trans_le h1⟩)
    fun h' h'' => h' ⟨h0.trans_lt h''.1, h''.2.trans_le h1⟩), ?_⟩, hout, hθ'k⟩
  obtain ⟨G, hG, hG', hGk⟩ := exists_axisMap (g := ![k, k, id])
    (fun i => by fin_cases i; exacts [hk, hk, IsPiecewiseAffine.id])
    (fun i => by fin_cases i; exacts [hm, hm, strictMono_id])
    fun i => by fin_cases i; exacts [hs, hs, Function.surjective_id]
  have hGm : ∀ i, StrictMono ((![k, k, id] : Fin 3 → ℝ → ℝ) i) := fun i => by
    fin_cases i; exacts [hm, hm, strictMono_id]
  have kX : KeepsMarks G univ (productMark FoldedLabel.glyph X) (productMark FoldedLabel.glyph X) :=
    keepsMarks_axisMap hG hG' hGk hGm fun q _ => by
      simp only [productMark, hGk]; exact hX (q 0) (q 1)
  have kX₀ : KeepsMarks G univ (productMark FoldedLabel.glyph X₀)
      (productMark FoldedLabel.glyph X₀) :=
    keepsMarks_axisMap hG hG' hGk hGm fun q _ => by
      simp only [productMark, hGk]; exact hX₀ (q 0) (q 1)
  have himg : ∀ S : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), S '' univ = univ := fun S => by
    rw [image_univ, S.surjective.range_eq]
  have hk3 := ((kX.symm htX (himg G)).trans h.keeps (mapsTo_univ _ _) htX.isVolume
    ((himg _).symm ▸ htX₀.isVolume)).trans kX₀ (mapsTo_univ _ _) htX.isVolume
    ((himg _).symm ▸ htX₀.isVolume)
  refine (Homeomorph.ext fun q => ?_ : (G.symm.trans (prismMap θ)).trans G = prismMap θ') ▸ hk3
  obtain ⟨p, rfl⟩ := G.surjective q
  show G (prismMap θ (G.symm (G p))) = _
  rw [G.symm_apply_apply]
  funext i
  rw [hGk]
  fin_cases i <;> simp [prismMap, hθ'k, hGk]

end DefectTQFT

end
