/-
The sum of the Rogers dilogarithms as the cocycle of an equivariant map to SL(3, ℂ).
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.RefinedValue
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.CosetValue
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.PrincipalPotentials
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.ScaleFour
import Canon.Lemmas.Ptolemy.Hexagon.Variation
import Canon.Lemmas.Ptolemy.PushValue
import Canon.Lemmas.Ptolemy.RegulatorComparison

/-!
# The Rogers sum as a value of the cocycle

An idealization of a continuous map has principal decorations; their flattenings are strong, and the
cosets of the quadratic forms of their vectors form a cycle of generic tuples. For an equivariant
map of hyperbolic space to `SL(3, ℂ)` that lies in the coset of the vector of a cusp on a horoball
there, four times the sum of the Rogers dilogarithms is the cocycle on the image of the part in
hyperbolic space of the chain of the lifts.

## Main definitions and results

* `Hyperbolic.CompleteStructure.symHom`: the representation on quadratic forms.
* `Hyperbolic.CompleteStructure.IsCuspCoordinates.ballsAbove`: the horoballs above a height.
* `Hyperbolic.CompleteStructure.IsCuspCoordinates.liftChain`: the chain in hyperbolic space.
* `Hyperbolic.CompleteStructure.IsCuspCoordinates.exists_scaleFour_sum_eq_chainCocycle`.
-/

set_option maxSynthPendingDepth 3

noncomputable section

open Set Topology Finsupp CrossRatioCocycle CuspChains SingularSubdivision DecoratedSimplex FiniteTypeFoundations
open scoped MatrixGroups Real

namespace FiniteTypeFoundations

/-- Twice the product of the areas of three vectors is invariant. -/
theorem tripleArea_smul (A : SL(2, ℂ)) (τ : Simplex 3) :
    tripleArea (A • τ) 0 1 2 = tripleArea τ 0 1 2 := by
  have hs : ∀ i, ∃ s : ℂ, s * s = 1 ∧
      ((A • τ).vertex i).rep = s • act A (τ.vertex i).rep := fun i => by
    have e : (A • τ).vertex i =
        SignedVec.mk (act A (τ.vertex i).rep) (act_ne_zero A (τ.vertex i).rep_ne_zero) := by
      rw [Simplex.smul_vertex, ← smul_mk A _ (τ.vertex i).rep_ne_zero, SignedVec.mk_rep]
    rcases (SignedVec.mk_eq_mk _ _).1 ((SignedVec.mk_rep _).trans e) with h | h
    · exact ⟨1, one_mul 1, h.trans (one_smul ℂ _).symm⟩
    · exact ⟨-1, by norm_num, h.trans (neg_one_smul ℂ _).symm⟩
  choose s hs hr using hs
  simp only [tripleArea, hr, area_smul_smul, area_act]
  linear_combination (2 * (area (τ.vertex 0).rep (τ.vertex 1).rep *
    area (τ.vertex 0).rep (τ.vertex 2).rep * area (τ.vertex 1).rep (τ.vertex 2).rep)) *
      ((s 1 * s 1) * (s 2 * s 2) * hs 0 + (s 2 * s 2) * hs 1 + hs 2)

/-- The correction of a face is invariant. -/
theorem faceTerm_smul (A : SL(2, ℂ)) (τ : Simplex 3) : faceTerm (A • τ) = faceTerm τ := by
  simp only [faceTerm, triShift, triLog, tripleArea_smul, Simplex.smul_len]

end FiniteTypeFoundations

namespace Hyperbolic.CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- The representation of the group on binary quadratic forms. -/
def symHom (hΓ : S.IsOriented) : S.Γ →* SL(3, ℂ) where
  toFun γ := Ptolemy.symPowerRep 3 ((lift hΓ).toFun γ)
  map_one' := by
    rcases (lift hΓ).map_one with h | h <;> rw [h]
    · exact map_one _
    · exact (symPowerRep_three_neg 1).trans (map_one _)
  map_mul' γ δ := by
    rcases (lift hΓ).map_mul γ δ with h | h <;> rw [h]
    · exact map_mul _ _ _
    · exact (symPowerRep_three_neg _).trans (map_mul _ _ _)

namespace IsCuspCoordinates

variable {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- The horoballs above a height at least one, with the deep neighbourhoods of those of height
two. -/
def ballsAbove (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (T : ℝ) (hT : 1 ≤ T) :
    letI := cuspAction hΓ
    BallSystem S.Γ UpperHalfSpace S.Cusp :=
  letI := cuspAction hΓ
  { h.ballSystem hΓ with
    ball := h.above hΓ T
    isOpen_ball := h.isOpen_above hΓ T
    eq_of_mem := h.eq_of_mem_above hΓ hT hT
    smul_mem_ball := h.smul_mem_above hΓ T
    ball_mem_nhd := fun p => ⟨h.coord hΓ p * dilationMatrix T (one_pos.trans_le hT),
      (moebiusAtInfinity_mul_dilationMatrix _ _ _).trans (h.coord_infty hΓ p),
      (horoball_mul_dilationMatrix _ _ _).subset⟩ }

/-- The part in hyperbolic space of the small chain of signed lifts, without the simplices in
horoballs. -/
def liftChain (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (T : ℝ) (hT : 1 ≤ T)
    {ι : Type*} [Fintype ι] (L : ι → C(stdSimplex ℝ (Fin 4), CuspidalHalfSpace S.Γ))
    (ε : ι → ℤ) : SChain UpperHalfSpace 3 :=
  letI := cuspAction hΓ
  (h.ballsAbove hΓ T hT).project (ContinuousMap.id _) 3
    ((h.ballsAbove hΓ T hT).toRelative 3 (∑ t, single (h.hatSimplex hΓ (L t)) (ε t)))

/-- Its image in the manifold is the projected chain. -/
theorem push_liftChain (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (T : ℝ)
    (hT : 1 ≤ T) {ι : Type*} [Fintype ι]
    (L : ι → C(stdSimplex ℝ (Fin 4), CuspidalHalfSpace S.Γ)) (ε : ι → ℤ) :
    letI := cuspAction hΓ
    push (projMap S) 3 (h.liftChain hΓ T hT L ε) =
      (h.ballsAbove hΓ T hT).project (projMap S) 3
        ((h.ballsAbove hΓ T hT).toRelative 3 (∑ t, single (h.hatSimplex hΓ (L t)) (ε t))) := by
  let _ := cuspAction hΓ
  rw [liftChain, ← LinearMap.comp_apply]
  refine LinearMap.congr_fun (Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_) _
  simp only [LinearMap.comp_apply, lsingle_apply, BallSystem.project, linearCombination_single,
    one_smul]
  rcases s with σ | p
  · exact push_single _ _ _
  · exact map_zero _

/-- **The Rogers sum is the cocycle of an equivariant map.** -/
theorem exists_scaleFour_sum_eq_chainCocycle (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (v : S.Cusp → SignedVec)
    (hv : letI := cuspAction hΓ; ∀ (γ : S.Γ) p, v (γ • p) = (lift hΓ).toFun γ • v p)
    (hvp : ∀ p, (v p).point = p.1) {T : ℝ} (hT : 1 ≤ T) (F : C(UpperHalfSpace, SL(3, ℂ)))
    (hF : ∀ (γ : S.Γ) x, F (γ • x) = symHom hΓ γ * F x)
    (hball : ∀ p, ∀ x ∈ h.above hΓ T p, (F x : Ptolemy.Coset 3) = symCoset (v p))
    {K : OrderedGluing} {φ : K.Space → CuspCompactification S.Γ} (hφ : Continuous φ)
    (D : IdealizationData S.Γ K φ) {ε : Fin K.numTet → ℤ} (hε : K.IsOrientation ε) :
    ∃ Fl : Fin K.numTet → FlattenedBloch.Flattening, (∀ t, (Fl t).z = D.shape t) ∧
      FlattenedBloch.IsStrongFlattening K ε Fl ∧
      scaleFour (∑ t, ε t • extendedRogers (Fl t)) =
        Gauge.chainCocycle 3 (push F 3 (h.liftChain hΓ T hT (h.closedLift hΓ hφ D) ε)) := by
  classical
  let _ := cuspAction hΓ
  obtain ⟨V, hVp, hVc, hne, hVg⟩ := h.exists_vertexVectors hΓ v hv hvp hφ D
  let σ : Fin K.numTet → Simplex 4 := fun t => .ofVertices (V t) (hne t)
  have hside : ∀ f, ∃ γ : S.Γ,
      γ • (h.hatLift hΓ hφ D f.1).comp (SingularSubdivision.face 2 f.2) =
        (h.hatLift hΓ hφ D (K.partner f).1).comp
          (SingularSubdivision.face 2 (K.partner f).2) ∧
      (lift hΓ).toFun γ • (σ f.1).face f.2 = (σ (K.partner f).1).face (K.partner f).2 := fun f => by
    obtain ⟨γ, hγ, -⟩ := h.exists_smul_face_eq hΓ hφ D f
    refine ⟨γ, hγ, Simplex.ext (funext (hVg f γ hγ)) (fun i j hij => ?_)⟩
    simp only [Simplex.smul_len, Simplex.face_len, σ, Simplex.ofVertices,
      Fin.succAbove_right_injective.eq_iff]
    rw [← hVg f γ hγ i, ← hVg f γ hγ j, areaSq_smul]
  -- the flattenings
  let G : Fin K.numTet → Fin 4 → Fin K.numTet → Fin 4 → SL(2, ℂ) → Prop := fun j i j' i' B =>
    K.partner (j, i) = (j', i') ∧ ∀ n : Fin 3, B • V j (i.succAbove n) = V j' (i'.succAbove n)
  obtain ⟨c, s, hs, hc, hg⟩ := exists_potentials_principal (G := G) hne
    (fun j i j' i' B hB => hB.2) σ fun _ => rfl
  have hz : ∀ t, (σ t).shape = (D.shape t).1 := fun t => (ratio_vertexVectors D hVp hne t).symm
  simp only [hz] at hc
  refine ⟨fun t => ⟨D.shape t, (σ t).flatP, (σ t).flatQ⟩, fun _ => rfl,
    StrongFlattening.isStrongFlattening_of_potentials hε c s hs (fun f n => ?_) (fun f => ?_), ?_⟩
  iterate 2
    obtain ⟨γ, hγ, -⟩ := h.exists_smul_face_eq hΓ hφ D f
    first
      | exact hc _ _ _ _ _ ⟨rfl, hVg f γ hγ⟩ n
      | exact hg _ _ _ _ _ ⟨rfl, hVg f γ hγ⟩
  have hfour : ∀ t, scaleFour (extendedRogers ⟨D.shape t, (σ t).flatP, (σ t).flatQ⟩) =
      fourRogers (σ t) := fun t => scaleFour_extendedRogers _ _
        (ratio_vertexVectors D hVp hne t) rfl rfl
  simp only [map_sum, map_zsmul, hfour]
  -- the corrections of the faces cancel
  let x : Fin K.numTet → Fin 4 → Ptolemy.Coset 3 := fun t i => symCoset (V t i)
  have hfaces : ∑ t, ε t • ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • faceTerm ((σ t).face i) = 0 := by
    simp only [Finset.smul_sum, smul_smul]
    rw [← Fintype.sum_prod_type' (f := fun t (i : Fin 4) =>
      (ε t * (-1) ^ (i : ℕ)) • faceTerm ((σ t).face i))]
    refine Finset.sum_involution (fun f _ => K.partner f) (fun f _ => ?_)
      (fun f _ hne' he => hne' ?_) (fun _ _ => Finset.mem_univ _) fun f _ => K.partner_partner f
    · obtain ⟨γ, -, hγ⟩ := hside f
      rw [hε.2 f, ← hγ, faceTerm_smul, neg_smul, add_neg_cancel]
    · have := hε.2 f
      rw [he] at this
      rw [show ε f.1 * (-1) ^ (f.2 : ℕ) = 0 by omega, zero_smul]
  have hR : ∑ t, ε t • fourRogers (σ t) =
      ∑ t, ε t • ExtendedBloch.regulatorHom (Ptolemy.cosetClass (x t)) := by
    simp only [x, fun t => regulatorHom_cosetClass_symCoset (V t) (hne t), smul_add,
      Finset.sum_add_distrib]
    rw [hfaces, add_zero]
  rw [hR]
  -- the comparison
  obtain ⟨ψ, η, hψ, hψ₀, hη, hψR⟩ :=
    Ptolemy.exists_comparisonMap (n := 3) (by norm_num) Ptolemy.isPathConstant_chainDefect
  let _ : MulAction S.Γ (Ptolemy.Coset 3) := MulAction.compHom _ (symHom hΓ)
  let _ : MulAction S.Γ SL(3, ℂ) := MulAction.compHom _ (symHom hΓ)
  have : ContinuousConstSMul S.Γ SL(3, ℂ) := ⟨fun γ => continuous_const_mul (symHom hΓ γ)⟩
  let _ : ∀ n, DistribMulAction S.Γ (Ptolemy.CosetChains 3 n) := fun n =>
    DistribMulAction.compHom (Ptolemy.CosetChains 3 n) (symHom hΓ)
  let Q := Ptolemy.cosetTuples (G := S.Γ) (n := 3) fun γ => ⟨symHom hΓ γ, fun _ => rfl⟩
  have key := (h.ballsAbove hΓ T hT).tupleCycle_eq_value_push (projMap S) Q
    (fun γ y hy => Subtype.ext (S.free γ.1 γ.2 y hy)) S.proj_isCoveringMap S.proj_surj
    (fun y y' => S.proj_eq_iff_exists_mem.trans
      ⟨fun ⟨γ, hγ, e⟩ => ⟨⟨γ, hγ⟩, e⟩, fun ⟨γ, e⟩ => ⟨γ.1, γ.2, e⟩⟩)
    (fun p => symCoset (v p)) (fun γ p => (congrArg symCoset (hv γ p)).trans (symCoset_smul _ _))
    F hF (fun y => (y : Ptolemy.Coset 3)) hball
    (fun n γ => Ptolemy.CosetChains.boundary_smul 3 n (symHom hΓ γ))
    (Ptolemy.CosetChains.exists_boundary_eq 3)
    (Ptolemy.CosetChains.exists_boundary_eq_of_augmentation 3) (Ptolemy.CosetChains.ofChain 3)
    (fun n γ => Ptolemy.CosetChains.ofChain_smul 3 n (symHom hΓ γ))
    (Ptolemy.CosetChains.boundary_ofChain 3) (Ptolemy.CosetChains.point 3)
    (fun γ => Ptolemy.CosetChains.point_smul 3 (symHom hΓ γ))
    (Ptolemy.CosetChains.augmentation_point 3) (Ptolemy.CosetChains.ofChain_zero_single 3)
    (Ptolemy.CosetChains.ofChain_succ_single_eq_zero 3) ψ
    ⟨fun n γ y => hψ.equivariant n (symHom hΓ γ) y, hψ.comm⟩ hψ₀ (Ptolemy.CosetChains.value 3)
    (fun γ => Ptolemy.CosetChains.value_smul 3 (symHom hΓ γ))
    (Ptolemy.CosetChains.value_boundary 3)
    (fun y => ExtendedBloch.regulatorHom (Ptolemy.cosetClass y)) η
    (fun γ => hη (symHom hΓ γ)) hψR (h.hatLift hΓ hφ D) x ε K.partner
    (fun t => ⟨(Ptolemy.cosetTuples_mem_three_iff _).2 (quadGeneric_symCoset (V t) (hne t)),
      fun u ⟨e, e', hee, he, he'⟩ => ⟨_, congrArg (h.hatHomeomorph hΓ).symm
        (h.closedLift_eq hΓ hφ D t u (stdSimplex.ne_vertex_of_ne_zero hee he he')).symm⟩,
      fun e p hp => congrArg symCoset (hVc t e p hp)⟩)
    K.partner_partner hε.2 (fun f => by
      obtain ⟨γ, hγ, hγ'⟩ := hside f
      refine ⟨γ, hγ, funext fun i => ?_⟩
      have e : (lift hΓ).toFun γ • V f.1 (f.2.succAbove i) =
          V (K.partner f).1 ((K.partner f).2.succAbove i) :=
        congrFun (congrArg Simplex.vertex hγ') i
      exact (symCoset_smul _ _).symm.trans (congrArg symCoset e))
    (h.liftChain hΓ T hT (h.closedLift hΓ hφ D) ε)
    fun W _ _ _ => congrArg W (h.push_liftChain hΓ T hT (h.closedLift hΓ hφ D) ε)
  exact key.trans (Ptolemy.CosetChains.value_ofChain 3 _)

end IsCuspCoordinates

end Hyperbolic.CompleteStructure

end
