/-
Rectilinear embeddings of d-cubes extended to n-cubes by the identity.
-/
import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal
import Canon.Lemmas.FactorizationHomology.FramingGraph

/-!
# Extension of rectilinear embeddings by the identity

For `d ≤ n` a rectilinear embedding of unions of `d`-cubes extends to one of unions of `n`-cubes
that is the identity in the last `n - d` coordinates, and so does its path of matrices.

## Main definitions

* `ChainFactorization.SliceExtension.restrict`, `pad`, `rest`: the linear maps of coordinates.
* `ChainFactorization.SliceExtension.extendGL`: the extension of invertible matrices.
* `ChainFactorization.SliceExtension.extendEmb`: the extension of rectilinear embeddings.
-/

open CategoryTheory Topology FactorizationHomology
open scoped unitInterval

noncomputable section

namespace ChainFactorization.SliceExtension

variable {d n : ℕ} (h : d ≤ n)

/-- The first `d` coordinates. -/
def restrict : (Fin n → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.castLE h j)

/-- The vector with the given first `d` coordinates and the others zero. -/
def pad : (Fin d → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    if hi : (i : ℕ) < d then ContinuousLinearMap.proj ⟨i, hi⟩ else 0

/-- The vector with the first `d` coordinates replaced by zero. -/
def rest (d n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => if (i : ℕ) < d then 0 else ContinuousLinearMap.proj i

theorem restrict_apply (v : Fin n → ℝ) (j : Fin d) : restrict h v j = v (Fin.castLE h j) := rfl

theorem pad_apply (w : Fin d → ℝ) (i : Fin n) :
    pad (n := n) w i = if hi : (i : ℕ) < d then w ⟨i, hi⟩ else 0 := by
  simp only [pad, ContinuousLinearMap.pi_apply]
  split <;> rfl

theorem rest_apply (v : Fin n → ℝ) (i : Fin n) :
    rest d n v i = if (i : ℕ) < d then 0 else v i := by
  simp only [rest, ContinuousLinearMap.pi_apply]
  split <;> rfl

theorem restrict_pad (w : Fin d → ℝ) : restrict h (pad (n := n) w) = w := by
  funext j
  simp [restrict_apply, pad_apply, j.is_lt]

theorem restrict_rest (v : Fin n → ℝ) : restrict h (rest d n v) = 0 := by
  funext j
  simp [restrict_apply, rest_apply, j.is_lt]

theorem rest_pad (w : Fin d → ℝ) : rest d n (pad (n := n) w) = 0 := by
  funext i
  simp only [rest_apply, pad_apply, Pi.zero_apply]
  split <;> simp_all

theorem rest_rest (v : Fin n → ℝ) : rest d n (rest d n v) = rest d n v := by
  funext i
  simp only [rest_apply]
  split <;> rfl

theorem pad_restrict_add_rest (v : Fin n → ℝ) : pad (restrict h v) + rest d n v = v := by
  funext i
  simp only [Pi.add_apply, pad_apply, rest_apply, restrict_apply]
  split <;> simp_all

/-- A linear map of `ℝ^d` extended by the identity of the last coordinates, as a map of monoids. -/
def extendCLM : ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) →* ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) where
  toFun L := pad.comp (L.comp (restrict h)) + rest d n
  map_one' := ContinuousLinearMap.ext (pad_restrict_add_rest h)
  map_mul' L L' := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [map_add, restrict_pad, restrict_rest, rest_pad, rest_rest]

theorem extendCLM_apply (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (v : Fin n → ℝ) :
    extendCLM h L v = pad (L (restrict h v)) + rest d n v :=
  rfl

theorem continuous_extendCLM : Continuous (extendCLM h) := by
  exact (continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).add continuous_const

/-- An invertible matrix extended by the identity of the last coordinates. -/
def extendGL : GLn d →* GLn n :=
  Units.map (extendCLM h)

theorem continuous_extendGL : Continuous (extendGL h) :=
  Continuous.units_map _ (continuous_extendCLM h)

/-- A rectilinear map of `d`-cubes extended by the identity of the last coordinates. -/
def extendRect (ρ : RectMap d) : RectMap n :=
  ⟨(fun i => if hi : (i : ℕ) < d then ρ.scale ⟨i, hi⟩ else 1,
    fun i => if hi : (i : ℕ) < d then ρ.shift ⟨i, hi⟩ else 0), fun i => by
    dsimp only
    split
    · exact ρ.2 _
    · simp⟩

/-- The first `d` coordinates of a point of the cube. -/
def cubeRestrict (y : Cube n) : Cube d :=
  ⟨restrict h y.1, fun j => y.2 (Fin.castLE h j)⟩

/-- The point of the cube with the first `d` coordinates replaced. -/
def cubeJoin (z : Cube d) (y : Cube n) : Cube n :=
  ⟨pad z.1 + rest d n y.1, fun i => by
    simp only [Pi.add_apply, pad_apply, rest_apply]
    split
    · simpa using z.2 _
    · simpa using y.2 i⟩

theorem continuous_cubeRestrict : Continuous (cubeRestrict h) :=
  ((restrict h).continuous.comp continuous_subtype_val).subtype_mk _

theorem continuous_cubeJoin : Continuous fun p : Cube d × Cube n => cubeJoin p.1 p.2 :=
  ((pad.continuous.comp (continuous_subtype_val.comp continuous_fst)).add
    ((rest d n).continuous.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem cubeJoin_apply_cubeRestrict (ρ : RectMap d) (y : Cube n) :
    cubeJoin (ρ.apply (cubeRestrict h y)) y = (extendRect ρ).apply y := by
  refine Subtype.ext (funext fun i => ?_)
  change ((pad (ρ.affine (restrict h y.1)) + rest d n y.1 : Fin n → ℝ)) i =
    (extendRect ρ).scale i * y.1 i + (extendRect ρ).shift i
  simp only [Pi.add_apply, pad_apply, rest_apply, RectMap.scale, RectMap.shift, extendRect]
  by_cases hi : (i : ℕ) < d <;> simp [hi, RectMap.affine, restrict_apply, RectMap.scale,
    RectMap.shift]

theorem extendGL_twist (ρ : RectMap d) (t : ℝ) :
    extendGL h (ρ.twist t) = (extendRect ρ : RectMap n).twist t := by
  refine Units.ext (ContinuousLinearMap.ext fun v => funext fun i => ?_)
  change ((pad (RectMap.diagCLM _ (restrict h v)) + rest d n v : Fin n → ℝ)) i =
    RectMap.diagCLM _ v i
  simp only [Pi.add_apply, pad_apply, rest_apply, RectMap.diagCLM_apply, RectMap.scale, extendRect]
  by_cases hi : (i : ℕ) < d <;> simp [hi, restrict_apply]

variable {k l : ℕ}

/-- The map of unions of `n`-cubes that is the given one on the first `d` coordinates. -/
def extendMap (j : C(Fin k × Cube d, Fin l × Cube d)) : C(Fin k × Cube n, Fin l × Cube n) where
  toFun p := ((j (p.1, cubeRestrict h p.2)).1, cubeJoin (j (p.1, cubeRestrict h p.2)).2 p.2)
  continuous_toFun := by
    have h₁ : Continuous fun p : Fin k × Cube n => j (p.1, cubeRestrict h p.2) :=
      j.continuous.comp (continuous_fst.prodMk ((continuous_cubeRestrict h).comp continuous_snd))
    exact (continuous_fst.comp h₁).prodMk
      (continuous_cubeJoin.comp ((continuous_snd.comp h₁).prodMk continuous_snd))

/-- The path of matrices extended by the identity. -/
def extendPath (γ : C((Fin k × Cube d) × I, GLn d)) : C((Fin k × Cube n) × I, GLn n) where
  toFun p := extendGL h (γ ((p.1.1, cubeRestrict h p.1.2), p.2))
  continuous_toFun := (continuous_extendGL h).comp (γ.continuous.comp
    (((continuous_fst.comp continuous_fst).prodMk
      ((continuous_cubeRestrict h).comp (continuous_snd.comp continuous_fst))).prodMk
        continuous_snd))

theorem isRectPair_extend {j : C(Fin k × Cube d, Fin l × Cube d)}
    {γ : C((Fin k × Cube d) × I, GLn d)} (hj : IsRectPair j γ) :
    IsRectPair (extendMap h j) (extendPath h γ) := by
  rw [isRectPair_iff] at hj ⊢
  refine ⟨fun p q hpq => ?_, fun c => ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj hpq
    have h₃ := congrArg Subtype.val h₂
    have h₄ : (j (p.1, cubeRestrict h p.2)).2.1 = (j (q.1, cubeRestrict h q.2)).2.1 := by
      have := congrArg (restrict h) h₃
      simpa [cubeJoin, map_add, restrict_pad, restrict_rest] using this
    have h₅ := hj.1 (Prod.ext h₁ (Subtype.ext h₄))
    obtain ⟨h₆, h₇⟩ := Prod.mk.inj h₅
    refine Prod.ext h₆ (Subtype.ext ?_)
    have h₈ : rest d n p.2.1 = rest d n q.2.1 := by
      have := congrArg (rest d n) h₃
      simpa [cubeJoin, map_add, rest_pad, rest_rest] using this
    rw [← pad_restrict_add_rest h p.2.1, ← pad_restrict_add_rest h q.2.1, h₈]
    exact congrArg (fun z : Cube d => pad z.1 + rest d n q.2.1) h₇
  · obtain ⟨c', ρ, hρ⟩ := hj.2 c
    refine ⟨c', extendRect ρ, fun y => ⟨?_, fun t => ?_⟩⟩
    · change ((j (c, cubeRestrict h y)).1, cubeJoin (j (c, cubeRestrict h y)).2 y) = _
      rw [(hρ _).1, cubeJoin_apply_cubeRestrict]
    · change extendGL h (γ ((c, cubeRestrict h y), t)) = _
      rw [(hρ _).2, extendGL_twist]

/-- A rectilinear embedding of unions of `d`-cubes extended to `n`-cubes. -/
def extendEmb {a b : CubeObj d} (f : a ⟶ b) :
    Emb1 (Sum.inl a.down : Piece n) (Sum.inl b.down) :=
  ⟨(extendMap h f.1.map, extendPath h f.1.path), (isRectPair_extend h f.2).isEmb1⟩

theorem extendEmb_map_apply {a b : CubeObj d} (f : a ⟶ b) (p : Fin a.down × Cube n) :
    (extendEmb h f).map p = ((f.1.map (p.1, cubeRestrict h p.2)).1,
      cubeJoin (f.1.map (p.1, cubeRestrict h p.2)).2 p.2) :=
  rfl

theorem cubeRestrict_cubeJoin (z : Cube d) (y : Cube n) :
    cubeRestrict h (cubeJoin z y) = z :=
  Subtype.ext (by simp [cubeRestrict, cubeJoin, map_add, restrict_pad, restrict_rest])

theorem cubeJoin_cubeJoin (z w : Cube d) (y : Cube n) :
    cubeJoin z (cubeJoin w y) = cubeJoin z y :=
  Subtype.ext (by simp [cubeJoin, map_add, rest_pad, rest_rest])

theorem extendEmb_id (a : CubeObj d) : extendEmb (n := n) h (𝟙 a) = Emb1.id _ := by
  refine Emb1.ext (ContinuousMap.ext fun p => ?_) (ContinuousMap.ext fun p => ?_)
  · refine Prod.ext rfl (Subtype.ext ?_)
    exact pad_restrict_add_rest h p.2.1
  · exact map_one (extendGL h)

theorem extendEmb_comp {a b c : CubeObj d} (f : a ⟶ b) (g : b ⟶ c) :
    extendEmb (n := n) h (f ≫ g) = (extendEmb h g).comp (extendEmb h f) := by
  refine Emb1.ext (ContinuousMap.ext fun p => ?_) (ContinuousMap.ext fun p => ?_)
  · change ((g.1.map (f.1.map (p.1, cubeRestrict h p.2))).1,
        cubeJoin (g.1.map (f.1.map (p.1, cubeRestrict h p.2))).2 p.2) = _
    change _ = (extendEmb h g).map ((extendEmb h f).map p)
    rw [extendEmb_map_apply, extendEmb_map_apply, cubeRestrict_cubeJoin, cubeJoin_cubeJoin]
  · obtain ⟨⟨c₀, y⟩, t⟩ := p
    change extendGL h ((g.1.comp f.1).path ((c₀, cubeRestrict h y), t)) = _
    rw [Emb1.comp_path_apply, map_mul, Emb1.comp_path_apply]
    change _ = extendGL h (g.1.path (((f.1.map (c₀, cubeRestrict h y)).1,
      cubeRestrict h (cubeJoin (f.1.map (c₀, cubeRestrict h y)).2 y)), t)) * _
    rw [cubeRestrict_cubeJoin]
    rfl

theorem continuous_extendEmb (a b : CubeObj d) :
    Continuous fun f : a ⟶ b => extendEmb (n := n) h f := by
  have hm : Continuous fun f : a ⟶ b => f.1.map :=
    (Emb1.continuous_map _ _).comp continuous_subtype_val
  have hp : Continuous fun f : a ⟶ b => f.1.path :=
    (Emb1.continuous_path _ _).comp continuous_subtype_val
  refine (Continuous.prodMk ?_ ?_).subtype_mk _
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h₁ : Continuous fun q : (a ⟶ b) × (Fin a.down × Cube n) =>
        q.1.1.map (q.2.1, cubeRestrict h q.2.2) :=
      continuous_eval.comp ((hm.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_cubeRestrict h).comp (continuous_snd.comp continuous_snd))))
    exact (continuous_fst.comp h₁).prodMk (continuous_cubeJoin.comp
      ((continuous_snd.comp h₁).prodMk (continuous_snd.comp continuous_snd)))
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (continuous_extendGL h).comp (continuous_eval.comp ((hp.comp continuous_fst).prodMk
      (((continuous_fst.comp (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_cubeRestrict h).comp
          (continuous_snd.comp (continuous_fst.comp continuous_snd)))).prodMk
        (continuous_snd.comp continuous_snd))))

end ChainFactorization.SliceExtension
