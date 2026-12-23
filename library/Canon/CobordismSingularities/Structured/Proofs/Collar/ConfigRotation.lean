import Canon.CobordismProgram.Noncompact.Proofs.Oriented.FrameParams
import Canon.CobordismSingularities.Proofs.Excision.CollarParts
import Canon.CobordismSingularities.Structured.Proofs.Collar.FieldPairing
import Canon.CobordismSingularities.Structured.Proofs.Collar.PointRotate

/-!
# The orthogonal group acting on configurations

Let rotation commute with the cones of a shape of length `k + 1`.  A family of matrices of size
`n - (k + 1)` over the parameters rotates the frames of a configuration to those of a
configuration: positions, labels, tangent spaces and collars are kept.  Simplices of the group on
extended simplices act through restriction to topological simplices, on all configurations and on
those without top stratum, compatibly with the structure maps and the inclusion.

## Main definitions

* `CobordismSingularities.Collar.rotateConfig γ σ`: a family with all values rotated.
* `CobordismSingularities.Collar.configModObj hX i`, `lowerModObj hX i`: the actions.

## Main results

* `CobordismSingularities.Collar.IsConfig.rotateConfig`: rotation keeps configurations.
* `CobordismSingularities.Collar.configIsModHom`, `lowerIsModHom`, `lowerInclusionIsModHom`: the
  structure maps and the inclusion are equivariant.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
  HigherBord
open CobordismLow CobordismLow.Opens
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

variable {n k l m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : SingularityShape n (k + 1)}

variable (X) in
/-- Rotation of a value by a matrix, continuous in both. -/
def rotationMap :
    C((configType X).Value × Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ, (configType X).Value) :=
  ⟨fun z ↦ pointRotate z.2 z.1,
    continuous_pointRotate.comp (continuous_snd.prodMk continuous_fst)⟩

variable (X) in
/-- All values are admissible. -/
theorem isAdmissible_rotationMap (W : Submodule ℝ (Canon.Bordism.Ambient n))
    (x : (configType X).Value) (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)
    (_ : (configType X).IsAdmissible W x) :
    (configType X).IsAdmissible W (rotationMap X (x, g)) :=
  trivial

/-- A family with the values over each parameter rotated by the matrix there. -/
def rotateConfig (γ : C(TopologicalSimplex a.len, Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
    (σ : StructuredFamily (fieldStructure (configType X)) m K a) :
    StructuredFamily (fieldStructure (configType X)) m K a :=
  pairField (rotationMap X) (isAdmissible_rotationMap X) γ σ

/-- The first `N` vectors of a rotated value are the first `N` rotated. -/
theorem pointRotate_snd_castLE {N : ℕ} (hd : n - (k + 1) ≤ N) (hN : N ≤ n)
    (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) (v : ConfigValue X) :
    (fun q : Fin N ↦ (pointRotate g v).2 (q.castLE hN)) =
      frameSMul (blockMatrix hd g) fun q : Fin N ↦ v.2 (q.castLE hN) :=
  funext fun q ↦
    (pointRotate_snd_apply g v (q.castLE hN)).trans
      (frameSMul_blockMatrix hd g (fun q : Fin N ↦ v.2 (q.castLE hN)) q).symm

/-- A lifted combination of vectors. -/
theorem liftVector_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (e : ι → Canon.Bordism.Ambient n) :
    liftVector (∑ i ∈ s, c i • e i) = ∑ i ∈ s, c i • liftVector (e i) := by
  refine Prod.ext (funext fun q ↦ ?_) ?_
  · simp only [liftVector, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply]
    split_ifs <;> simp
  · simp only [liftVector, Prod.snd_sum, Prod.smul_snd]

/-- A matrix and its inverse cancel on values. -/
theorem pointRotate_inv_pointRotate (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)
    (v : ConfigValue X) : pointRotate g⁻¹ (pointRotate g v) = v := by
  rw [← pointRotate_mul, inv_mul_cancel, pointRotate_one]

/-- The inverse of a matrix and the matrix cancel on values. -/
theorem pointRotate_pointRotate_inv (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)
    (v : ConfigValue X) : pointRotate g (pointRotate g⁻¹ v) = v := by
  rw [← pointRotate_mul, mul_inv_cancel, pointRotate_one]

/-- Membership in a rotated set. -/
theorem mem_rotateSlice_iff (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)
    (S : Set (Point n l × ConfigValue X)) (z : Point n l × ConfigValue X) :
    z ∈ rotateSlice g S ↔ (z.1, pointRotate g⁻¹ z.2) ∈ S := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    show (w.1, pointRotate g⁻¹ (pointRotate g w.2)) ∈ S
    rwa [pointRotate_inv_pointRotate]
  · exact fun h ↦ ⟨_, h, Prod.ext rfl (pointRotate_pointRotate_inv g z.2)⟩

/-- A cone at a parameter only reads the points at that parameter. -/
theorem mem_coneSet_iff_param (i : Fin (k + 1)) (S : Set (Point n l × ConfigValue X))
    (z : Point n l × ConfigValue X) :
    z ∈ coneSet i S ↔ z ∈ coneSet i {w | w ∈ S ∧ w.1.2 = z.1.2} := by
  constructor
  · rintro ⟨zS, hS, x, hx, j, zE, hE, r, hr, h₁, h⟩
    exact ⟨zS, ⟨hS, (congrArg Prod.snd h₁).symm⟩, x, hx, j, zE, hE, r, hr, h₁, h⟩
  · rintro ⟨zS, hS, h⟩
    exact ⟨zS, hS.1, h⟩

/-- The folded points of a rotated part. -/
theorem mem_strata_rotateConfig
    (γ : C(TopologicalSimplex a.len, Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
    (σ : StructuredFamily (fieldStructure (configType X)) m K a) (β : Fin m)
    (z : Point n a.len × ConfigValue X) :
    z ∈ strata (rotateConfig γ σ) β ↔ (z.1, pointRotate (γ z.1.2)⁻¹ z.2) ∈ strata σ β := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p, hp, Prod.ext rfl ?_⟩
    exact pointRotate_inv_pointRotate (γ p.2) _
  · rintro ⟨p, hp, he⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 he
    refine ⟨p, hp, Prod.ext h₁ ?_⟩
    show z.2 = pointRotate (γ p.2) (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩)
    rw [← show z.1.2 = p.2 from (congrArg Prod.snd h₁ :)]
    exact (pointRotate_pointRotate_inv _ _).symm.trans (congrArg (pointRotate (γ z.1.2)) h₂)

variable (hX : IsRotationStable X)

include hX in
/-- **Rotation keeps configurations.** -/
theorem IsConfig.rotateConfig {σ : StructuredFamily (fieldStructure (configType X)) m K a}
    (hσ : IsConfig σ)
    (γ : C(TopologicalSimplex a.len, Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) :
    IsConfig (Collar.rotateConfig γ σ) := by
  intro β
  refine ⟨⟨fun p hp ↦ (hσ β).standIn p hp, fun p hp y hy hfold ↦ ?_,
    fun p hp ↦ (hσ β).support p hp⟩, fun p hp hpos ↦ ?_, fun i q₀ hq₀ ↦ ?_⟩
  · obtain ⟨h, hv⟩ := (hσ β).invariant p hp y hy hfold
    exact ⟨h, congrArg (pointRotate (γ p.1.2)) hv⟩
  · obtain ⟨hli, hvec⟩ := (hσ β).frame p hp hpos
    have hcod : codim (value σ p) < k + 1 + 1 := (value σ p).1.ofTopology.1.isLt
    have hd : n - (k + 1) ≤ n - codim (value σ p) := by omega
    refine ⟨?_, fun q ↦ ⟨?_, fun hq ↦ ?_⟩⟩
    · show LinearIndependent ℝ fun d : Fin (n - codim (value σ p)) ↦
        (pointRotate (γ p.1.2) (value σ p)).2 (d.castLE _)
      exact (pointRotate_snd_castLE hd (Nat.sub_le _ _) (γ p.1.2) (value σ p)).symm ▸
        CobordismProgram.Oriented.linearIndependent_frameSMul _ hli
    · show liftVector (∑ r, _ • (value σ p).2 r) ∈ _
      rw [liftVector_sum]
      exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (hvec r).1
    · show (pointRotate (γ p.1.2) (value σ p)).2 q = 0
      have hq' : n - codim (value σ p) ≤ (q : ℕ) := hq
      exact ((pointRotate_snd_apply (γ p.1.2) (value σ p) q).trans (dif_neg (by omega))).trans
        ((hvec q).2 hq)
  · obtain ⟨O, hO, hq, c, hc, hiff⟩ := (hσ β).collar i q₀ hq₀
    refine ⟨O, hO, hq, c, hc, fun z hzO hzi hzc ↦ ?_⟩
    have hset : {w | w ∈ strata (Collar.rotateConfig γ σ) β ∧ w.1.2 = z.1.2} =
        rotateSlice (γ z.1.2) {w | w ∈ strata σ β ∧ w.1.2 = z.1.2} := by
      ext w
      rw [mem_rotateSlice_iff]
      show w ∈ strata (Collar.rotateConfig γ σ) β ∧ w.1.2 = z.1.2 ↔ _ ∧ w.1.2 = z.1.2
      rw [mem_strata_rotateConfig]
      exact and_congr_left fun h ↦ by rw [h]
    rw [mem_strata_rotateConfig, hiff (z.1, pointRotate (γ z.1.2)⁻¹ z.2) hzO hzi hzc,
      mem_coneSet_iff_param i _ z, hset, hX, mem_rotateSlice_iff]
    exact mem_coneSet_iff_param i (strata σ β) (z.1, pointRotate (γ z.1.2)⁻¹ z.2)

include hX in
/-- Simplices of the group keep configurations. -/
theorem mem_configSub_rotate {i : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (σ : ((fieldBord (configType X)).obj i).obj L)
    (g : (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).obj L)
    (h : (configSub X).Mem σ) :
    (configSub X).Mem
      ((fieldPairing (rotationMap X) (isAdmissible_rotationMap X) i).app L (σ, g)) :=
  IsConfig.rotateConfig hX h (stdRestrict g)

include hX in
/-- Simplices of the group keep configurations without top stratum. -/
theorem mem_lowerSub_rotate {i : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (σ : ((fieldBord (configType X)).obj i).obj L)
    (g : (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).obj L)
    (h : (lowerSub X).Mem σ) :
    (lowerSub X).Mem
      ((fieldPairing (rotationMap X) (isAdmissible_rotationMap X) i).app L (σ, g)) :=
  ⟨mem_configSub_rotate hX σ g h.1, h.2⟩

/-- The action of `O(n - (k + 1))` on a subdiagram that rotation keeps. -/
abbrev subModObj {S : Local.Sub (fieldBord (configType X))}
    (h : ∀ {i : Local.Index n} {L : SimplexCategoryᵒᵖ}
      (σ : ((fieldBord (configType X)).obj i).obj L)
      (g : (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).obj L), S.Mem σ →
        S.Mem ((fieldPairing (rotationMap X) (isAdmissible_rotationMap X) i).app L (σ, g)))
    (i : Local.Index n) :
    ModObj (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) (S.toDiagram.obj i) where
  smul := (β_ _ _).hom ≫ subPairing h i
  one_smul := by
    ext L z
    exact Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ pointRotate_one _)
  mul_smul := by
    ext L z
    exact Subtype.ext (StructuredFamily.eq_of_value_eq
      (Eq.trans (b := z.2.1.family) rfl rfl) fun p _ _ ↦ pointRotate_mul _ _ _)

/-- The action on configurations. -/
abbrev configModObj (i : Local.Index n) :
    ModObj (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
      ((configSub X).toDiagram.obj i) :=
  subModObj (mem_configSub_rotate hX) i

/-- The action on configurations without top stratum. -/
abbrev lowerModObj (i : Local.Index n) :
    ModObj (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
      ((lowerSub X).toDiagram.obj i) :=
  subModObj (mem_lowerSub_rotate hX) i

/-- The structure maps of a subdiagram that rotation keeps are equivariant. -/
theorem subIsModHom {S : Local.Sub (fieldBord (configType X))}
    (h : ∀ {i : Local.Index n} {L : SimplexCategoryᵒᵖ}
      (σ : ((fieldBord (configType X)).obj i).obj L)
      (g : (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).obj L), S.Mem σ →
        S.Mem ((fieldPairing (rotationMap X) (isAdmissible_rotationMap X) i).app L (σ, g)))
    (i j : Local.Index n) (f : i ⟶ j) :
    @IsModHom _ _ _ _ _ _ _ _ _ _ (subModObj h i) (subModObj h j) (S.toDiagram.map f) := by
  let _ := subModObj h i
  let _ := subModObj h j
  exact ⟨by
    ext L z
    refine Subtype.ext (StructuredFamily.eq_of_value_eq
      (Eq.trans (b := (((fieldBord (configType X)).map f).app L z.2.1).family) rfl rfl)
      fun p hp hp' ↦ ?_)
    refine congrArg (fun s ↦ pointRotate (stdRestrict z.1 s) _) ?_
    show TopologicalSimplex.map (𝟙 L.unop) (TopologicalSimplex.map (𝟙 L.unop) p.2) = p.2
    simp⟩

/-- The structure maps of configurations are equivariant. -/
theorem configIsModHom (i j : Local.Index n) (f : i ⟶ j) :
    @IsModHom _ _ _ _ _ _ _ _ _ _ (configModObj hX i) (configModObj hX j)
      ((configSub X).toDiagram.map f) :=
  subIsModHom _ i j f

/-- The structure maps of configurations without top stratum are equivariant. -/
theorem lowerIsModHom (i j : Local.Index n) (f : i ⟶ j) :
    @IsModHom _ _ _ _ _ _ _ _ _ _ (lowerModObj hX i) (lowerModObj hX j)
      ((lowerSub X).toDiagram.map f) :=
  subIsModHom _ i j f

/-- The inclusion of the configurations without top stratum is equivariant. -/
theorem lowerInclusionIsModHom (h : lowerSub X ≤ configSub X) (i : Local.Index n) :
    @IsModHom _ _ _ _ _ _ _ _ _ _ (lowerModObj hX i) (configModObj hX i)
      ((Local.Sub.homOfLE h).app i) := by
  let _ := lowerModObj hX i
  let _ := configModObj hX i
  exact ⟨by
    ext L z
    rfl⟩

end CobordismSingularities.Collar
