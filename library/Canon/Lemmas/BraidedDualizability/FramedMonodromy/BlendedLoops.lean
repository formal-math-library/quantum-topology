/-
Loops of one framed diffeomorphism have one value.
-/
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.CanonicalLoops
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.Mixing

/-!
# Loops of one framed diffeomorphism

A family along a line of the plane that starts at the marking, ends at its composite with a
framed diffeomorphism and has the matrices of the homotopy between is joined to the canonical
loop by a square: at height `σ` the convex combination of the two embeddings, with the copy of
the canonical one in fresh coordinates times a factor that vanishes on the vertical sides only.
So a multiplicative function on edges takes its canonical value on every mapping loop.

## Main results

* `BraidedDualizability.FFT.IsEdgeCocycle.eq_canonical`: families along a line.
* `BraidedDualizability.FFT.IsEdgeCocycle.eq_canonical_of_isMappingLoop`: mapping loops.
-/

open CategoryTheory Opposite Bundle Set Function HigherBord HigherBord.PBordFrGamma HigherCat
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace BraidedDualizability.FFT

/-- A smooth function with values in the unit interval that vanishes at `0` and `1` only. -/
def sideFactor (t : ℝ) : ℝ := (t * (1 - t)) ^ 2 / (1 + (t * (1 - t)) ^ 2)

/-- The factor lies in the unit interval. -/
theorem sideFactor_mem (t : ℝ) : sideFactor t ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (sq_nonneg _) (add_nonneg zero_le_one (sq_nonneg _)),
    (div_le_one (by positivity)).2 (le_add_of_nonneg_left zero_le_one)⟩

/-- The factor vanishes at `0` and `1` only. -/
theorem sideFactor_eq_zero {t : ℝ} : sideFactor t = 0 ↔ t = 0 ∨ t = 1 := by
  have h : (1 + (t * (1 - t)) ^ 2 : ℝ) ≠ 0 := by positivity
  simp [sideFactor, h, sub_eq_zero, @eq_comm ℝ 1 t]

/-- The factor is smooth. -/
theorem contDiff_sideFactor : ContDiff ℝ ∞ sideFactor := by
  have h : ContDiff ℝ ∞ fun t : ℝ => (t * (1 - t)) ^ 2 :=
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).pow 2
  exact h.div (contDiff_const.add h) fun t => by positivity

/-- Equal combinations of two pairs have an equal component; if both pairs are diagonal or the
fresh copy is there, the first. -/
theorem eq_or_eq_of_combine_eq {N n : ℕ} {c d : ℝ} {u w u' w' : (Fin N → ℝ) × (Fin n → ℝ)}
    (h : combine N n ![1 - c, c, 0] ![d, 0] (u, w, u) =
      combine N n ![1 - c, c, 0] ![d, 0] (u', w', u'))
    (hd : d ≠ 0 ∨ c = 0 ∨ c = 1 ∨ (w = u ∧ w' = u')) : u = u' ∨ w = w' := by
  obtain ⟨o, f⟩ := oldProj_combine ![1 - c, c, 0] ![d, 0] u w u
  obtain ⟨o', f'⟩ := oldProj_combine ![1 - c, c, 0] ![d, 0] u' w' u'
  have ho := o.symm.trans ((congrArg (oldProj N n) h).trans o')
  have hf := f.symm.trans ((congrArg (freshProj N n) h).trans f')
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul,
    add_zero] at ho hf
  rcases hd with hd | rfl | rfl | ⟨rfl, rfl⟩
  · exact Or.inl (smul_right_injective _ hd hf)
  · exact Or.inl (by simpa using ho)
  · exact Or.inr (by simpa using ho)
  · exact Or.inl (by simpa [← add_smul] using ho)

variable {n r R : ℕ} [NeZero n] {K : Fin n → SimplexCategory} {M : Type} [TopologicalSpace M]
  [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ n) M]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
  {hF : Manifold.IsTangentFraming F}
  {p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}

/-- A family along a line of the plane is a loop of a framed diffeomorphism at a marked vertex:
at time `0` it is the marking and at time `1` its composite with the diffeomorphism, both with
the intervals of the vertex, and between them it has the matrices of the homotopy. -/
structure IsLoopFamily (D : PlanarFamily n R (fun i => (K i).len) M) (A : ℝ →L[ℝ] ℝ × ℝ)
    (p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌)
    (j : M → (Fin r → ℝ) × (Fin n → ℝ)) (φ : Manifold.FramedDiffeo hF) : Prop where
  start : ∀ x, extendZeroProd R n (D.map (A 0, x)) = extendZeroProd r n (j x)
  finish : ∀ x,
    extendZeroProd R n (D.map (A 1, x)) = extendZeroProd r n (j (φ.toHomeomorph x))
  matrix : ∀ (t : unitInterval) (x : M),
    D.matrix (A t, x) = φ.homotopy (unitInterval.symm t, x)
  lo : ∀ t, t = 0 ∨ t = 1 → ∀ a b, D.lo a b (A t) = (p.1.1 a).a b (ExtSimplex.vertex 0)
  hi : ∀ t, t = 0 ∨ t = 1 → ∀ a b, D.hi a b (A t) = (p.1.1 a).b b (ExtSimplex.vertex 0)

variable {D : PlanarFamily n R (fun i => (K i).len) M} {A : ℝ →L[ℝ] ℝ × ℝ}
  {φ : Manifold.FramedDiffeo hF}

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] in
/-- The two embeddings of a square agree on its vertical sides. -/
theorem IsLoopFamily.sides_eq (hl : IsLoopFamily D A p j φ) {t : ℝ} (ht : t = 0 ∨ t = 1) (x : M) :
    padProd R (R + (r + (r + n))) n (D.map (A t, x)) =
      padProd (r + (r + n)) (R + (r + (r + n))) n (isotopy j φ t x) := by
  refine extendZeroProd_injective _ n ?_
  rw [extendZeroProd_padProd (Nat.le_add_right _ _),
    extendZeroProd_padProd (Nat.le_add_left _ _)]
  rcases ht with rfl | rfl
  · rw [hl.start, extendZeroProd_isotopy_zero]
  · rw [hl.finish, extendZeroProd_isotopy_one]

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] in
/-- The coefficient of the fresh copy vanishes at heights `0`, `1` and times `0`, `1` only. -/
theorem blend_cases (q : ℝ × ℝ) :
    (1 - Real.smoothTransition q.2) * Real.smoothTransition q.2 * sideFactor q.1 ≠ 0 ∨
      Real.smoothTransition q.2 = 0 ∨ Real.smoothTransition q.2 = 1 ∨ q.1 = 0 ∨ q.1 = 1 := by
  by_cases hd : (1 - Real.smoothTransition q.2) * Real.smoothTransition q.2 * sideFactor q.1 = 0
  · rcases mul_eq_zero.1 hd with h' | h'
    · rcases mul_eq_zero.1 h' with h'' | h''
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · exact Or.inr (Or.inl h'')
    · exact Or.inr (Or.inr (Or.inr (sideFactor_eq_zero.1 h')))
  · exact Or.inl hd

variable (D A j φ) in
/-- The combination of the canonical isotopy and a family along a line: the convex combination at
the height, and the fresh copy of the isotopy. -/
def blendMap (q : (ℝ × ℝ) × M) :
    (Fin (R + (r + (r + n)) + (R + (r + (r + n)) + n)) → ℝ) × (Fin n → ℝ) :=
  combine (R + (r + (r + n))) n
    ![1 - Real.smoothTransition q.1.2, Real.smoothTransition q.1.2, 0]
    ![(1 - Real.smoothTransition q.1.2) * Real.smoothTransition q.1.2 * sideFactor q.1.1, 0]
    (padProd (r + (r + n)) (R + (r + (r + n))) n (isotopy j φ q.1.1 q.2),
      padProd R (R + (r + (r + n))) n (D.map (A q.1.1, q.2)),
      padProd (r + (r + n)) (R + (r + (r + n))) n (isotopy j φ q.1.1 q.2))

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] in
/-- The combination is smooth. -/
theorem contMDiff_blendMap (hj : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ n))
      𝓘(ℝ, (Fin (R + (r + (r + n)) + (R + (r + (r + n)) + n)) → ℝ) × (Fin n → ℝ)) ∞
      (blendMap j D A φ) := by
  have h₁ := (contMDiff_isotopy φ hj).comp
    ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd :
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ n)) (𝓘(ℝ, ℝ).prod (𝓡∂ n)) ∞
        fun q : (ℝ × ℝ) × M => (q.1.1, q.2))
  have h₂ := D.smooth.comp
    (((A.contDiff.comp contDiff_fst).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd :
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ n)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ n)) ∞
        fun q : (ℝ × ℝ) × M => (A q.1.1, q.2))
  have hS : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × (((Fin (r + (r + n)) → ℝ) × (Fin n → ℝ)) ×
      ((Fin R → ℝ) × (Fin n → ℝ))) => Real.smoothTransition z.1.2 :=
    Real.smoothTransition.contDiff.comp (contDiff_snd.comp contDiff_fst)
  have h₃ := (contDiff_combine (r := R + (r + (r + n))) (n := n)
    (a := fun z => ![1 - Real.smoothTransition z.1.2, Real.smoothTransition z.1.2, 0])
    (d := fun z =>
      ![(1 - Real.smoothTransition z.1.2) * Real.smoothTransition z.1.2 * sideFactor z.1.1, 0])
    (U := fun z : (ℝ × ℝ) × (((Fin (r + (r + n)) → ℝ) × (Fin n → ℝ)) ×
      ((Fin R → ℝ) × (Fin n → ℝ))) =>
        (padProd (r + (r + n)) (R + (r + (r + n))) n z.2.1,
          padProd R (R + (r + (r + n))) n z.2.2,
          padProd (r + (r + n)) (R + (r + (r + n))) n z.2.1))
    (Fin.forall_fin_succ.2 ⟨contDiff_const.sub hS,
      Fin.forall_fin_two.2 ⟨hS, contDiff_const⟩⟩)
    (Fin.forall_fin_two.2 ⟨((contDiff_const.sub hS).mul hS).mul
      (contDiff_sideFactor.comp (contDiff_fst.comp contDiff_fst)), contDiff_const⟩)
    (((padProd _ _ n).contDiff.comp contDiff_snd.fst).prodMk
      (((padProd _ _ n).contDiff.comp contDiff_snd.snd).prodMk
        ((padProd _ _ n).contDiff.comp contDiff_snd.fst)))).comp_contMDiff
    (contMDiff_fst.prodMk_space (h₁.prodMk_space h₂))
  simp only [Function.comp_def] at h₃
  exact h₃

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] in
/-- The combination is injective at every point of the square. -/
theorem injective_blendMap (hinj : Function.Injective j) (hl : IsLoopFamily D A p j φ) (q : ℝ × ℝ) :
    Function.Injective fun x => blendMap j D A φ (q, x) := fun x y e => by
  have hu : Function.Injective fun z =>
      padProd (r + (r + n)) (R + (r + (r + n))) n (isotopy j φ q.1 z) := fun a b e' =>
    injective_isotopy φ hinj q.1 (extendZeroProd_injective _ n
      ((extendZeroProd_padProd (Nat.le_add_left _ _) n _).symm.trans
        ((congrArg (extendZeroProd _ n) e').trans
          (extendZeroProd_padProd (Nat.le_add_left _ _) n _))))
  have hw : Function.Injective fun z =>
      padProd R (R + (r + (r + n))) n (D.map (A q.1, z)) := fun a b e' =>
    D.injective (A q.1) (extendZeroProd_injective _ n
      ((extendZeroProd_padProd (Nat.le_add_right _ _) n _).symm.trans
        ((congrArg (extendZeroProd _ n) e').trans
          (extendZeroProd_padProd (Nat.le_add_right _ _) n _))))
  refine (eq_or_eq_of_combine_eq e ?_).elim (fun e' => hu e') fun e' => hw e'
  rcases blend_cases q with h' | h' | h' | h'
  · exact Or.inl h'
  · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr (Or.inl h'))
  · exact Or.inr (Or.inr (Or.inr ⟨hl.sides_eq h' x, hl.sides_eq h' y⟩))

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] in
/-- The combination has injective differentials along the manifold. -/
theorem injective_mfderiv_blendMap
    (hj : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x))
    (hl : IsLoopFamily D A p j φ) (q : ℝ × ℝ) (x : M) :
    Function.Injective (mfderiv (𝓡∂ n)
      𝓘(ℝ, (Fin (R + (r + (r + n)) + (R + (r + (r + n)) + n)) → ℝ) × (Fin n → ℝ))
      (fun y => blendMap j D A φ (q, y)) x) := fun v w e => by
  have hi : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin (r + (r + n)) → ℝ) × (Fin n → ℝ))
      (isotopy j φ q.1) x :=
    ((contMDiff_isotopy φ hj).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
      (by simp)
  have hm : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ))
      (fun z => D.map (A q.1, z)) x :=
    (D.smooth.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have hu : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin (R + (r + (r + n))) → ℝ) × (Fin n → ℝ))
      (fun z => padProd (r + (r + n)) (R + (r + (r + n))) n (isotopy j φ q.1 z)) x :=
    ((padProd _ _ n).contMDiff.mdifferentiableAt (n := ∞) (by simp)).comp x hi
  have hw : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin (R + (r + (r + n))) → ℝ) × (Fin n → ℝ))
      (fun z => padProd R (R + (r + (r + n))) n (D.map (A q.1, z))) x :=
    ((padProd _ _ n).contMDiff.mdifferentiableAt (n := ∞) (by simp)).comp x hm
  have key := mfderiv_apply_triple (combine (R + (r + (r + n))) n
    ![1 - Real.smoothTransition q.2, Real.smoothTransition q.2, 0]
    ![(1 - Real.smoothTransition q.2) * Real.smoothTransition q.2 * sideFactor q.1, 0]) hu hw hu
  have hcases := blend_cases q
  refine (eq_or_eq_of_combine_eq ((key v).symm.trans (e.trans (key w))) ?_).elim
    (fun e' => injective_mfderiv_isotopy φ hj hd q.1 x (extendZeroProd_injective _ n
      ((extendZeroProd_mfderiv_eq hu hi (fun z =>
        extendZeroProd_padProd (Nat.le_add_left _ _) n _) v).symm.trans
          ((congrArg (extendZeroProd _ n) e').trans (extendZeroProd_mfderiv_eq hu hi (fun z =>
            extendZeroProd_padProd (Nat.le_add_left _ _) n _) w)))))
    fun e' => D.immersive (A q.1) x (extendZeroProd_injective _ n
      ((extendZeroProd_mfderiv_eq hw hm (fun z =>
        extendZeroProd_padProd (Nat.le_add_right _ _) n _) v).symm.trans
          ((congrArg (extendZeroProd _ n) e').trans (extendZeroProd_mfderiv_eq hw hm (fun z =>
            extendZeroProd_padProd (Nat.le_add_right _ _) n _) w))))
  rcases hcases with h' | h' | h' | h'
  · exact Or.inl h'
  · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr (Or.inl h'))
  · have hfun : (fun z => padProd R (R + (r + (r + n))) n (D.map (A q.1, z))) =
        fun z => padProd (r + (r + n)) (R + (r + (r + n))) n (isotopy j φ q.1 z) :=
      funext fun z => hl.sides_eq h' z
    refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩)) <;> (rw [hfun]; rfl)

omit [T2Space M] [SecondCountableTopology M] [BoundarylessManifold (𝓡∂ n) M] in
/-- The combination is bounded in the first factor, as the family along the line is and the
isotopy is in both. -/
theorem isBounded_blendMap (hj : Continuous j) :
    Bornology.IsBounded (range fun q => (blendMap j D A φ q).1) := by
  let N := R + (r + (r + n))
  have hT : IsCompact (closure (range fun q => (D.map q).1)) := D.bounded.isCompact_closure
  have hf : Continuous fun z : (ℝ × ℝ) × (((Fin (r + (r + n)) → ℝ) × (Fin n → ℝ)) ×
      (Fin R → ℝ)) => (combine N n ![1 - z.1.1, z.1.1, 0] ![z.1.2, 0]
        (padProd (r + (r + n)) N n z.2.1, padProd R N n (z.2.2, 0),
          padProd (r + (r + n)) N n z.2.1)).1 :=
    (contDiff_combine (r := N) (n := n)
      (a := fun z : (ℝ × ℝ) × (((Fin (r + (r + n)) → ℝ) × (Fin n → ℝ)) × (Fin R → ℝ)) =>
        ![1 - z.1.1, z.1.1, 0])
      (d := fun z => ![z.1.2, 0])
      (U := fun z => (padProd (r + (r + n)) N n z.2.1, padProd R N n (z.2.2, 0),
        padProd (r + (r + n)) N n z.2.1))
      (Fin.forall_fin_succ.2 ⟨contDiff_const.sub contDiff_fst.fst,
      Fin.forall_fin_two.2 ⟨contDiff_fst.fst, contDiff_const⟩⟩)
      (Fin.forall_fin_two.2 ⟨contDiff_fst.snd, contDiff_const⟩)
      (((padProd _ _ n).contDiff.comp contDiff_snd.fst).prodMk
        (((padProd _ _ n).contDiff.comp (contDiff_snd.snd.prodMk contDiff_const)).prodMk
          ((padProd _ _ n).contDiff.comp contDiff_snd.fst)))).continuous.fst
  have hc : Continuous fun q : unitInterval × M =>
      ((q.1 : ℝ), (j q.2, j (φ.toHomeomorph q.2))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk ((hj.comp continuous_snd).prodMk
      (hj.comp (φ.toHomeomorph.continuous.comp continuous_snd)))
  have hmix := (contDiff_mix r n).continuous.comp hc
  simp only [Function.comp_def] at hmix
  have hiso := isCompact_range hmix
  refine ((((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).prod (hiso.prod hT)).image hf).isBounded.subset
      (range_subset_iff.2 fun q => ?_)
  have h0 := Real.smoothTransition.nonneg q.1.2
  have h1 := Real.smoothTransition.le_one q.1.2
  obtain ⟨s0, s1⟩ := sideFactor_mem q.1.1
  refine ⟨((Real.smoothTransition q.1.2,
    (1 - Real.smoothTransition q.1.2) * Real.smoothTransition q.1.2 * sideFactor q.1.1),
    isotopy j φ q.1.1 q.2, (D.map (A q.1.1, q.2)).1),
    ⟨⟨⟨h0, h1⟩, mul_nonneg (mul_nonneg (by linarith) h0) s0,
      mul_le_one₀ (mul_le_one₀ (by linarith) h0 h1) s0 s1⟩,
      ⟨(⟨_, Real.smoothTransition.nonneg q.1.1, Real.smoothTransition.le_one q.1.1⟩, q.2), rfl⟩,
      subset_closure ⟨_, rfl⟩⟩, ?_⟩
  simp [blendMap, N, combine_apply, padProd]

variable (hp : PBordFrGamma.IsClosedFramedManifold p M F) (h : PBordFrGamma.IsMarking p M F j)

/-- The square between the canonical loop and a family along a line. -/
def blendFamily (hl : IsLoopFamily D A p j φ) :
    PlanarFamily n (R + (r + (r + n)) + (R + (r + (r + n)) + n)) (fun i => (K i).len) M where
  map := blendMap j D A φ
  smooth := contMDiff_blendMap h.1
  injective := injective_blendMap h.2.1 hl
  immersive := injective_mfderiv_blendMap h.1 h.2.2.1 hl
  bounded := isBounded_blendMap h.1.continuous
  matrix := ⟨fun q => D.matrix (A ((projIcc 0 1 zero_le_one q.1.1 : ℝ) +
      (q.1.1 - projIcc 0 1 zero_le_one q.1.1) * Real.smoothTransition q.1.2), q.2),
    D.matrix.continuous.comp ((A.continuous.comp
      ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst.fst)).add
        ((continuous_fst.fst.sub (continuous_subtype_val.comp
          (continuous_projIcc.comp continuous_fst.fst))).mul
            (Real.smoothTransition.continuous.comp continuous_fst.snd)))).prodMk continuous_snd)⟩
  level := hp.1
  lo i b q := (1 - Real.smoothTransition q.2) * (p.1.1 i).a b (ExtSimplex.vertex 0) +
    Real.smoothTransition q.2 * D.lo i b (A q.1)
  hi i b q := (1 - Real.smoothTransition q.2) * (p.1.1 i).b b (ExtSimplex.vertex 0) +
    Real.smoothTransition q.2 * D.hi i b (A q.1)
  smooth_lo i b := ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_snd)).mul
    contDiff_const).add ((Real.smoothTransition.contDiff.comp contDiff_snd).mul
      ((D.smooth_lo i b).comp (A.contDiff.comp contDiff_fst)))
  smooth_hi i b := ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_snd)).mul
    contDiff_const).add ((Real.smoothTransition.contDiff.comp contDiff_snd).mul
      ((D.smooth_hi i b).comp (A.contDiff.comp contDiff_fst)))
  lt i b q := by
    have h0 := Real.smoothTransition.nonneg q.2
    have h1 := Real.smoothTransition.le_one q.2
    have l1 := (p.1.1 i).lt b (ExtSimplex.vertex 0)
    have l2 := D.lt i b (A q.1)
    rcases h1.eq_or_lt with e | e
    · rw [e]
      linarith
    · nlinarith [mul_pos (sub_pos.2 e) (sub_pos.2 l1), mul_nonneg h0 (sub_pos.2 l2).le]
  lo_mono i b b' hb q := add_le_add
    (mul_le_mul_of_nonneg_left ((p.1.1 i).a_mono b b' hb _)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)))
    (mul_le_mul_of_nonneg_left (D.lo_mono i b b' hb _) (Real.smoothTransition.nonneg _))
  hi_mono i b b' hb q := add_le_add
    (mul_le_mul_of_nonneg_left ((p.1.1 i).b_mono b b' hb _)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)))
    (mul_le_mul_of_nonneg_left (D.hi_mono i b b' hb _) (Real.smoothTransition.nonneg _))
  between q x i := by
    have hcan := (canonicalFamily hp h φ).between (q.1, 0) x i
    change _ < (blendMap j D A φ (q, x)).2 i ∧ (blendMap j D A φ (q, x)).2 i < _
    rw [blendMap, combine_snd]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero]
    exact between_convex (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) hcan
      (D.between (A q.1) x i)

/-- At the times `0` and `1` the square is the marked vertex. -/
theorem isVertexAt_blendFamily (hl : IsLoopFamily D A p j φ) (t s : ℝ) (ht : t = 0 ∨ t = 1) :
    (blendFamily hp h hl).IsVertexAt F p j (t, s) := by
  have hpad : ∀ x, extendZeroProd _ n ((blendFamily hp h hl).map ((t, s), x)) =
      extendZeroProd _ n (isotopy j φ t x) := fun x => by
    refine Eq.trans (congrArg (extendZeroProd _ n) ?_)
      ((extendZeroProd_padProd (Nat.le_add_right (R + (r + (r + n))) _) n _).trans
        (extendZeroProd_padProd (Nat.le_add_left (r + (r + n)) R) n _))
    change combine _ n _ _ (_, padProd R _ n (D.map (A t, x)), _) = _
    rw [hl.sides_eq ht x, combine_apply, sideFactor_eq_zero.2 ht]
    simp [← add_smul]
  have hclamp : (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) +
      (t - projIcc (0 : ℝ) 1 zero_le_one t) * Real.smoothTransition s = t := by
    rcases ht with rfl | rfl <;> simp [projIcc_left, projIcc_right]
  refine ⟨fun a b => ?_, fun a b => ?_, ?_⟩
  · change _ * _ + _ * D.lo a b (A t) = _
    rw [hl.lo t ht]
    ring
  · change _ * _ + _ * D.hi a b (A t) = _
    rw [hl.hi t ht]
    ring
  rcases ht with rfl | rfl
  · refine ⟨id, surjective_id, mdifferentiable_id,
      fun x => (hpad x).trans (extendZeroProd_isotopy_zero _ x), fun x v => ?_⟩
    change mfderiv (𝓡∂ n) (𝓡∂ n) id x (F x ((D.matrix (A _, x)).val v)) = F x v
    have e : D.matrix (A 0, x) = 1 := (hl.matrix 0 x).trans
      ((congrArg (fun u => φ.homotopy (u, x)) unitInterval.symm_zero).trans (φ.homotopy_one x))
    rw [hclamp, e, mfderiv_id]
    rfl
  · refine ⟨φ.toHomeomorph, φ.toHomeomorph.surjective, φ.smooth.mdifferentiable (by simp),
      fun x => (hpad x).trans (extendZeroProd_isotopy_one _ x), fun x v => ?_⟩
    change mfderiv (𝓡∂ n) (𝓡∂ n) φ.toHomeomorph x (F x ((D.matrix (A _, x)).val v)) = _
    have e : D.matrix (A 1, x) = φ.homotopy (0, x) :=
      (hl.matrix 1 x).trans (congrArg (fun u => φ.homotopy (u, x)) unitInterval.symm_one)
    rw [hclamp, e]
    exact φ.homotopy_zero x v

variable {hp h}

/-- A multiplicative function takes on a family along a line the value of the canonical loop. -/
theorem IsEdgeCocycle.eq_canonical {G : Type*} [Monoid G]
    {μ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋1⦌ → G} (hμ : IsEdgeCocycle p μ)
    (hl : IsLoopFamily D A p j φ) :
    μ (D.simplex hF (A.comp (ContinuousLinearMap.proj 1))) = μ (canonicalLoop hp h φ) := by
  have hsum : ∀ s : ExtSimplex 1, s.1 0 + s.1 1 = 1 := fun s => by
    simpa [Fin.sum_univ_two] using s.2
  have hbot : (blendFamily hp h hl).simplex hF timeLine = canonicalLoop hp h φ := by
    refine PlanarFamily.simplex_congr hF (fun s i b => ?_) (fun s i b => ?_) (fun s x => ?_)
      fun s x => ?_
    · change (1 - Real.smoothTransition 0) * _ + Real.smoothTransition 0 * _ = _
      rw [Real.smoothTransition.zero]
      simp [canonicalFamily, isotopyFamily]
    · change (1 - Real.smoothTransition 0) * _ + Real.smoothTransition 0 * _ = _
      rw [Real.smoothTransition.zero]
      simp [canonicalFamily, isotopyFamily]
    · refine Eq.trans (congrArg (extendZeroProd _ n) ?_)
        ((extendZeroProd_padProd (Nat.le_add_right (R + (r + (r + n))) _) n _).trans
          (extendZeroProd_padProd (Nat.le_add_left (r + (r + n)) R) n _))
      change combine _ n ![1 - Real.smoothTransition 0, _, 0] _ (_, _, _) = _
      rw [Real.smoothTransition.zero, combine_apply]
      simp [canonicalFamily, isotopyFamily]
    · change D.matrix (A (_ + (_ - _) * Real.smoothTransition 0), x) =
        φ.homotopy (projIcc 0 1 zero_le_one (1 - s.1 1), x)
      rw [Real.smoothTransition.zero, mul_zero, add_zero, hl.matrix, projIcc_one_sub]
      rfl
  have htop : (blendFamily hp h hl).simplex hF topLine =
      D.simplex hF (A.comp (ContinuousLinearMap.proj 1)) := by
    refine PlanarFamily.simplex_congr hF (fun s i b => ?_) (fun s i b => ?_) (fun s x => ?_)
      fun s x => ?_
    · change (1 - Real.smoothTransition (s.1 0 + s.1 1)) * _ + _ = D.lo i b (A (s.1 1))
      simp [hsum, Real.smoothTransition.one]
    · change (1 - Real.smoothTransition (s.1 0 + s.1 1)) * _ + _ = D.hi i b (A (s.1 1))
      simp [hsum, Real.smoothTransition.one]
    · refine Eq.trans (congrArg (extendZeroProd _ n) ?_)
        ((extendZeroProd_padProd (Nat.le_add_right (R + (r + (r + n))) _) n _).trans
          (extendZeroProd_padProd (Nat.le_add_right R (r + (r + n))) n _))
      change combine _ n ![1 - Real.smoothTransition (s.1 0 + s.1 1), _, 0] _ (_, _, _) = _
      simp [hsum, Real.smoothTransition.one, combine_apply]
    · change D.matrix (A (_ + (_ - _) * Real.smoothTransition (s.1 0 + s.1 1)), x) =
        D.matrix (A (s.1 1), x)
      simp [hsum, Real.smoothTransition.one]
  rw [← htop, ← hbot]
  exact (hμ.square hp h hF _ (isVertexAt_blendFamily hp h hl)).symm

/-- A multiplicative function takes on a mapping loop at the vertex the value of the canonical
loop of some framed diffeomorphism of its class. -/
theorem IsEdgeCocycle.eq_canonical_of_isMappingLoop {G : Type*} [Monoid G]
    {μ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋1⦌ → G} (hμ : IsEdgeCocycle p μ)
    {γ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋1⦌} {a : Manifold.FramedMCG hF}
    (hγ : PBordFrGamma.IsMappingLoop γ M hF j a)
    (hends : ∀ i : Fin 2, StableStrTuple.spatial (fun _ : Fin 1 => i) γ = p) :
    ∃ φ : Manifold.FramedDiffeo hF, (QuotientGroup.mk φ : Manifold.FramedMCG hF) = a ∧
      μ γ = μ (canonicalLoop hp h φ) := by
  obtain ⟨φ, R, D, ha, rfl, h0, h1, hm⟩ := exists_planarFamily_of_isMappingLoop hγ
  let A : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inl ℝ ℝ ℝ
  have hA : timeLine = A.comp (ContinuousLinearMap.proj 1) := rfl
  have hint : ∀ (i : Fin 2) a b,
      D.lo a b (A (if i = 0 then 0 else 1)) = (p.1.1 a).a b (ExtSimplex.vertex 0) ∧
      D.hi a b (A (if i = 0 then 0 else 1)) = (p.1.1 a).b b (ExtSimplex.vertex 0) := fun i a b => by
    have e := hends i
    rw [D.spatial_simplex hF] at e
    have hv : timeLine.comp (ExtSimplex.pushforward fun _ : Fin 1 => i) (ExtSimplex.vertex 0).1 =
        A (if i = 0 then 0 else 1) :=
      (apply_pushforward_corner timeLine i _).trans (by fin_cases i <;> simp [A])
    rw [← hv]
    exact ⟨congrArg (fun q => (q.1.1 a).a b (ExtSimplex.vertex 0)) e,
      congrArg (fun q => (q.1.1 a).b b (ExtSimplex.vertex 0)) e⟩
  refine ⟨φ, ha, ?_⟩
  rw [hA]
  refine hμ.eq_canonical ⟨h0, h1, hm, ?_, ?_⟩
  · rintro t (rfl | rfl) a b
    exacts [(hint 0 a b).1, (hint 1 a b).1]
  · rintro t (rfl | rfl) a b
    exacts [(hint 0 a b).2, (hint 1 a b).2]

end BraidedDualizability.FFT
