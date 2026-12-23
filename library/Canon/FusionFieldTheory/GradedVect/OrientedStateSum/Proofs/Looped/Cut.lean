/-
A closed oriented manifold cut at a regular level as a composable pair of bordisms.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.Basic
import Canon.Lemmas.Bordism.Higher.ClosedManifoldCell
import Canon.Lemmas.FusionFieldTheory.Closed.Manifold
import Canon.Lemmas.Manifold.LevelBicollar.Fields

/-!
# Cutting a closed manifold at a regular level

Let `f` be a smooth function on a closed oriented manifold of dimension three with the regular
value zero. The manifold, embedded with last coordinate `f`, and three intervals in the last
direction, the middle one a small one around zero, are a cell of multi-index `(1, 1, 2)` with
empty faces in the first two directions: its long edge is the manifold, its two short edges are
the parts below and above the level, and its middle vertex is the neighbourhood of the level.

## Main results

* `FusionFieldTheory.exists_cutVertex`: the cell.
-/

open CategoryTheory Opposite Simplicial Bundle Module Set HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

/-- Three intervals: a low one, the one of radius `ε` around zero and a high one. -/
def cutInterval (C ε : ℝ) (hε : 0 < ε) (hC : ε ≤ C) : IntSimplex 2 0 where
  a j _ := ![-C - 1, -ε, C] j
  b j _ := ![-C, ε, C + 1] j
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt j _ := by
    fin_cases j <;> simp
    linarith
  a_mono i j hij _ := by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  b_mono i j hij _ := by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle 3 E).TotalSpace}
  {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ 3) M]

/-- **A closed manifold cut at a regular level.** The embedding `j` has the coordinates `0`, `0`,
`f`; the cell `t` has unit faces; its long edge is the manifold with its orientation and all its
points; its first and last vertex are empty; and its short edges and middle vertex are the parts
where `f < ε`, `-ε < f` and `|f| < ε`, the midpoint of the middle interval being zero. -/
theorem exists_cutVertex
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    (o : Manifold.Orientation (𝓡∂ 3) M) {f : M → ℝ} (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ) ∞ f)
    (hreg : ∀ m, f m = 0 → mfderiv (𝓡∂ 3) 𝓘(ℝ) f m ≠ 0) :
    ∃ (r : ℕ) (j : M → (Fin r → ℝ) × (Fin 3 → ℝ)) (ε : ℝ)
      (t : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op (loopIndex 2 ((consFunctor 0).obj (⦋2⦌, zeroIndex 0))))) _⦋0⦌),
      (0 < ε ∧ ∀ m, |f m| ≤ ε → mfderiv (𝓡∂ 3) 𝓘(ℝ) f m ≠ 0) ∧
      (∀ m, (j m).2 = ![0, 0, f m]) ∧
      closedCells.HasUnitFaces 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
        ((consFunctor 0).obj (⦋2⦌, zeroIndex 0)) t ∧
      (∃ p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
          (op fun _ : Fin 3 => SimplexCategory.mk 1)) _⦋0⦌,
        p ≍ (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
          (loopedMap (SimplexCategory.δ (1 : Fin 3))).op).app (op ⦋0⦌) t ∧
          PBordStrGamma.IsClosedOrientedManifold pr φ p M o ∧
          PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ p o j ∧ p.1.2 0 = t.1.2 0) ∧
      (∀ v : Fin 3, v ≠ 1 →
        ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
          (loopedMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v)).op).app (op ⦋0⦌) t).1.2 0 = ∅) ∧
      (GraphInf.support (EuclideanSpace ℝ (Fin 3)) E
          (((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
            (loopedMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)).op).app (op ⦋0⦌) t).1.2 0) =
          (fun m => Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0)) '' {m | |f m| < ε} ∧
        ((t.1.1 2).a 1 (ExtSimplex.vertex 0) = -ε ∧ (t.1.1 2).b 1 (ExtSimplex.vertex 0) = ε)) ∧
      GraphInf.support (EuclideanSpace ℝ (Fin 3)) E
          (((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
            (loopedMap (SimplexCategory.δ (2 : Fin 3))).op).app (op ⦋0⦌) t).1.2 0) =
          (fun m => Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0)) '' {m | f m < ε} ∧
      GraphInf.support (EuclideanSpace ℝ (Fin 3)) E
          (((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
            (loopedMap (SimplexCategory.δ (0 : Fin 3))).op).app (op ⦋0⦌) t).1.2 0) =
          (fun m => Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0)) '' {m | -ε < f m} := by
  classical
  -- the height and the intervals
  obtain ⟨B, hB⟩ := (isCompact_range hf.continuous).isBounded.exists_norm_le
  obtain ⟨ε, hε, -, hεreg⟩ := Manifold.exists_pos_forall_abs_sub_le_mfderiv_ne_zero hf
    (c := 0) one_pos ((isClosed_Icc.preimage hf.continuous).isCompact) hreg
  simp only [sub_zero] at hεreg
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  set C : ℝ := max B 0 + ε + 1 with hC
  have hfC : ∀ m, -C < f m ∧ f m < C := fun m => by
    have h := abs_le.1 ((Real.norm_eq_abs _).symm.le.trans (hB _ (mem_range_self m)))
    have := le_max_left B 0
    constructor <;> linarith [h.1, h.2]
  have hεC : ε ≤ C := by linarith
  let I : ∀ i : Fin 3,
      IntSimplex ((loopIndex 2 ((consFunctor 0).obj (⦋2⦌, zeroIndex 0))) i).len 0 := fun i =>
    match i with
    | 0 => IntSimplex.constPair 0 (-2) (-1) 1 2 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    | 1 => IntSimplex.constPair 0 (-2) (-1) 1 2 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    | 2 => cutInterval C ε hε hεC
  -- the embedding
  obtain ⟨r, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ 3) (M := M)
  let Λ : EuclideanSpace ℝ (Fin r) × ℝ →L[ℝ] (Fin r → ℝ) × (Fin 3 → ℝ) :=
    (((EuclideanSpace.equiv (Fin r) ℝ).toContinuousLinearMap).comp
      (ContinuousLinearMap.fst ℝ _ _)).prod
      (ContinuousLinearMap.pi ![0, 0, ContinuousLinearMap.snd ℝ _ _])
  have hΛ : ∀ u, (Λ u).1 = EuclideanSpace.equiv (Fin r) ℝ u.1 ∧ (Λ u).2 = ![0, 0, u.2] :=
    fun u => ⟨rfl, funext fun i => by fin_cases i <;> rfl⟩
  let j : M → (Fin r → ℝ) × (Fin 3 → ℝ) := fun m => Λ (e m, f m)
  have hj : ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 3 → ℝ)) ∞ j :=
    Λ.contMDiff.comp (he.prodMk_space hf)
  let equiv := (EuclideanSpace.equiv (Fin r) ℝ).toContinuousLinearMap
  let π₁ := ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin 3 → ℝ)
  let π₂ : (Fin r → ℝ) × (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 2).comp (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin 3 → ℝ))
  have hjD₁ : ∀ m v, (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 3 → ℝ)) j m v).1 =
      equiv (mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) e m v) := by
    intro m v
    have h₁ := mfderiv_comp m π₁.differentiableAt.mdifferentiableAt
      (hj.mdifferentiableAt (by simp) (x := m))
    have h₂ := mfderiv_comp m equiv.differentiableAt.mdifferentiableAt
      (he.mdifferentiableAt (by simp) (x := m))
    rw [mfderiv_eq_fderiv, π₁.fderiv] at h₁
    rw [mfderiv_eq_fderiv, equiv.fderiv] at h₂
    exact (DFunLike.congr_fun h₁ v).symm.trans (DFunLike.congr_fun h₂ v)
  have hjD₂ : ∀ m v, (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 3 → ℝ)) j m v).2 2 =
      mfderiv (𝓡∂ 3) 𝓘(ℝ) f m v := by
    intro m v
    have h := mfderiv_comp m π₂.differentiableAt.mdifferentiableAt
      (hj.mdifferentiableAt (by simp) (x := m))
    rw [mfderiv_eq_fderiv, π₂.fderiv] at h
    exact (DFunLike.congr_fun h v).symm
  have hinj : Function.Injective j := fun a b h => hemb.injective
    ((EuclideanSpace.equiv (Fin r) ℝ).injective (congrArg Prod.fst h))
  have hd : ∀ m, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 3 → ℝ)) j m) := by
    intro m a b h
    have h' := congrArg Prod.fst h
    rw [hjD₁, hjD₁] at h'
    exact hde m ((EuclideanSpace.equiv (Fin r) ℝ).injective h')
  have hcoord : ∀ m, (j m).2 = ![0, 0, f m] := fun m => (hΛ _).2
  -- the bordism
  have hbox : ∀ m i, (I i).a 0 (ExtSimplex.vertex 0) < (j m).2 i ∧
      (j m).2 i < (I i).b (Fin.last _) (ExtSimplex.vertex 0) := by
    intro m i
    rw [hcoord]
    fin_cases i
    · exact ⟨show (-2 : ℝ) < 0 by norm_num, show (0 : ℝ) < 2 by norm_num⟩
    · exact ⟨show (-2 : ℝ) < 0 by norm_num, show (0 : ℝ) < 2 by norm_num⟩
    · exact ⟨show -C - 1 < f m by linarith [(hfC m).1], show f m < C + 1 by linarith [(hfC m).2]⟩
  have hcut : ∀ m i s, (I i).a s (ExtSimplex.vertex 0) ≤ (j m).2 i →
      (j m).2 i ≤ (I i).b s (ExtSimplex.vertex 0) → ∀ w : Fin 3 → ℝ,
        ∃ v : TangentSpace (𝓡∂ 3) m, ∀ i', i ≤ i' →
          (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 3 → ℝ)) j m v).2 i' = w i' := by
    intro m i s h1 h2 w
    rw [hcoord] at h1 h2
    fin_cases i
    · fin_cases s
      · exact absurd (show (0 : ℝ) ≤ -1 from h2) (by norm_num)
      · exact absurd (show (1 : ℝ) ≤ 0 from h1) (by norm_num)
    · fin_cases s
      · exact absurd (show (0 : ℝ) ≤ -1 from h2) (by norm_num)
      · exact absurd (show (1 : ℝ) ≤ 0 from h1) (by norm_num)
    · fin_cases s
      · exact absurd (show f m ≤ -C from h2) (by linarith [(hfC m).1])
      · have hne := hεreg m (abs_le.2 ⟨show -ε ≤ f m from h1, show f m ≤ ε from h2⟩)
        obtain ⟨v₀, hv₀⟩ : ∃ v₀, mfderiv (𝓡∂ 3) 𝓘(ℝ) f m v₀ ≠ (0 : ℝ) := by
          by_contra h
          push Not at h
          exact hne (ContinuousLinearMap.ext h)
        let c : ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ) f m v₀
        refine ⟨(w 2 / c) • v₀, fun i' hi' => ?_⟩
        obtain rfl : i' = 2 := le_antisymm (Fin.le_last i') hi'
        rw [hjD₂]
        rw [map_smul]
        exact div_mul_cancel₀ (w 2) (show c ≠ 0 from hv₀)
      · exact absurd (show C ≤ f m from h1) (by linarith [(hfC m).2])
  obtain ⟨τ, hτI, hτM⟩ := exists_pBordSimplex_range_of_cuts hj hinj hd
    (K := fun i => ((loopIndex 2 ((consFunctor 0).obj (⦋2⦌, zeroIndex 0))) i).len) I hbox hcut
  obtain ⟨σ, hσI, hσS, hσfr⟩ := exists_strSimplex_range hφ o hj hinj hd τ hτM
  let t : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op (loopIndex 2 ((consFunctor 0).obj (⦋2⦌, zeroIndex 0))))) _⦋0⦌ :=
    ⟨(I, fun _ => σ.graphInf), ⟨r, fun _ => ⟨σ, hσI.trans hτI, rfl⟩⟩,
      fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩
  let pt : M → TotalInf 3 0 := fun m => Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0)
  -- the points of a face
  have hface : ∀ {L : Fin 3 → SimplexCategory}
      (g : L ⟶ loopIndex 2 ((consFunctor 0).obj (⦋2⦌, zeroIndex 0))) (s : Set M),
      (∀ m, ((j m).2, ExtSimplex.vertex 0) ∈ boxFamily
        (fun i => (I i).reindex (g i).toOrderHom) ↔ m ∈ s) →
      GraphInf.support (EuclideanSpace ℝ (Fin 3)) E
        (((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map g.op).app
          (op ⦋0⦌) t).1.2 0) = pt '' s := by
    intro L g s hs
    ext y
    constructor
    · rintro ⟨z, ⟨hz, hzb⟩, rfl⟩
      obtain ⟨m, hm⟩ := hσS.subset ⟨z, hz, rfl⟩
      have hb : ((j m).2, ExtSimplex.vertex 0) = z.1.1.2 :=
        congrArg (fun y : TotalInf 3 0 => y.2) hm
      exact ⟨m, (hs m).1 (hb ▸ hzb), hm⟩
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨z, hz, hzm⟩ := hσS.superset (mem_range_self m)
      refine ⟨z, ⟨hz, ?_⟩, hzm⟩
      have hb : z.1.1.2 = ((j m).2, ExtSimplex.vertex 0) :=
        congrArg (fun y : TotalInf 3 0 => y.2) hzm
      show z.1.1.2 ∈ boxFamily fun i => (I i).reindex (g i).toOrderHom
      exact hb ▸ (hs m).2 hm
  have hempty : ∀ {L : Fin 3 → SimplexCategory}
      (g : L ⟶ loopIndex 2 ((consFunctor 0).obj (⦋2⦌, zeroIndex 0))),
      (∀ m, ((j m).2, ExtSimplex.vertex 0) ∉ boxFamily
        (fun i => (I i).reindex (g i).toOrderHom)) →
      ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map g.op).app
        (op ⦋0⦌) t).1.2 0 = ∅ := fun g hg => image_eq_empty.1
    ((hface g ∅ fun m => iff_of_false (hg m) (notMem_empty m)).trans (image_empty _))
  -- the faces in the first two directions
  have hsides : ∀ (L : Fin 3 → SimplexCategory)
      (g : L ⟶ loopIndex 2 ((consFunctor 0).obj (⦋2⦌, zeroIndex 0))) (i : Fin 3), (i : ℕ) < 2 →
      (∀ a b, (g i).toOrderHom a = (g i).toOrderHom b) →
      ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map g.op).app
        (op ⦋0⦌) t).1.2 0 = ∅ := by
    intro L g i hi hg
    refine hempty g fun m hm => ?_
    have h := hm i
    rw [hcoord] at h
    change (I i).a ((g i).toOrderHom 0) _ < _ ∧ _ < (I i).b ((g i).toOrderHom (Fin.last _)) _ at h
    rw [← hg 0 (Fin.last _)] at h
    generalize (g i).toOrderHom 0 = c at h
    fin_cases i
    · fin_cases c
      · exact absurd (show (0 : ℝ) < -1 from h.2) (by norm_num)
      · exact absurd (show (1 : ℝ) < 0 from h.1) (by norm_num)
    · fin_cases c
      · exact absurd (show (0 : ℝ) < -1 from h.2) (by norm_num)
      · exact absurd (show (1 : ℝ) < 0 from h.1) (by norm_num)
    · exact absurd hi (by norm_num)
  -- the boxes of the faces in the last direction
  have hbox' : ∀ {K : SimplexCategory} (g : K ⟶ ⦋2⦌) (m : M),
      ((j m).2, ExtSimplex.vertex 0) ∈ boxFamily
        (fun i => (I i).reindex (loopedMap g i).toOrderHom) ↔
      (![-C - 1, -ε, C] (g.toOrderHom 0) < f m ∧
        f m < ![-C, ε, C + 1] (g.toOrderHom (Fin.last _))) := by
    intro K g m
    constructor
    · intro h
      have h2 := h 2
      rw [hcoord] at h2
      exact h2
    · intro h i
      rw [hcoord]
      fin_cases i
      · exact ⟨show (-2 : ℝ) < 0 by norm_num, show (0 : ℝ) < 2 by norm_num⟩
      · exact ⟨show (-2 : ℝ) < 0 by norm_num, show (0 : ℝ) < 2 by norm_num⟩
      · exact h
  refine ⟨r, j, ε, t, ⟨hε, hεreg⟩, hcoord, ?_, ?_, fun v hv => ?_, ⟨?_, rfl, rfl⟩, ?_, ?_⟩
  · exact closedCells.hasUnitFaces_of_haveSameFaces 2 (n := 1) _ _ t _
      (PBordStrGamma.haveSameFaces_empty (EuclideanSpace ℝ (Fin 3)) E 3 2 (m := 1) _ t hsides)
  · have hL : (fun _ : Fin 3 => (⦋1⦌ : SimplexCategory)) =
        loopIndex 2 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) :=
      funext fun i => by fin_cases i <;> rfl
    let g : (fun _ : Fin 3 => (⦋1⦌ : SimplexCategory)) ⟶
        loopIndex 2 ((consFunctor 0).obj (⦋2⦌, zeroIndex 0)) := fun i =>
      match i with
      | 0 => 𝟙 ⦋1⦌
      | 1 => 𝟙 ⦋1⦌
      | 2 => SimplexCategory.δ (1 : Fin 3)
    have hg : g = eqToHom hL ≫ loopedMap (SimplexCategory.δ (1 : Fin 3)) := funext fun i => by
      show g i = eqToHom hL i ≫ loopedMap (SimplexCategory.δ (1 : Fin 3)) i
      rw [Functor.eqToHom_proj]
      fin_cases i <;> rfl
    let p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op fun _ : Fin 3 => (⦋1⦌ : SimplexCategory))) _⦋0⦌ :=
      (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map g.op).app (op ⦋0⦌) t
    have hall : ∀ m, ((j m).2, ExtSimplex.vertex 0) ∈
        boxFamily (fun i => (I i).reindex (g i).toOrderHom) := by
      intro m i
      rw [hcoord]
      fin_cases i
      · exact ⟨show (-2 : ℝ) < 0 by norm_num, show (0 : ℝ) < 2 by norm_num⟩
      · exact ⟨show (-2 : ℝ) < 0 by norm_num, show (0 : ℝ) < 2 by norm_num⟩
      · exact ⟨show -C - 1 < f m by linarith [(hfC m).1], show f m < C + 1 by linarith [(hfC m).2]⟩
    have hgraph : p.1.2 0 = t.1.2 0 := inter_eq_left.2 fun z hz => by
      obtain ⟨m, hm⟩ := hσS.subset ⟨z, hz, rfl⟩
      have hb : ((j m).2, ExtSimplex.vertex 0) = z.1.1.2 :=
        congrArg (fun y : TotalInf 3 0 => y.2) hm
      show z.1.1.2 ∈ boxFamily fun i => (I i).reindex (g i).toOrderHom
      exact hb ▸ hall m
    have hemb' : PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ p o j := by
      refine ⟨hj, hinj, hd, (congrArg _ hgraph).trans hσS, fun m i => ?_, fun m => ?_⟩
      · rw [hcoord]
        fin_cases i
        · exact ⟨show (-1 : ℝ) < 0 by norm_num, show (0 : ℝ) < 1 by norm_num⟩
        · exact ⟨show (-1 : ℝ) < 0 by norm_num, show (0 : ℝ) < 1 by norm_num⟩
        · exact hfC m
      · obtain ⟨b, q, hb, hbq⟩ := hσfr m
        exact ⟨b, q, hb, fun i => hgraph.symm ▸ hbq i⟩
    refine ⟨p, ?_, ⟨hφ, r, j, hemb'⟩, hemb', hgraph⟩
    have hheq : ∀ {L L' : Fin 3 → SimplexCategory} (h : L = L') (q : (((PBordStrGamma
        (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op L')) _⦋0⦌),
        (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map (eqToHom h).op).app
          (op ⦋0⦌) q ≍ q := by
      intro L L' h q
      subst h
      rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
      rfl
    refine HEq.trans (heq_of_eq ?_) (hheq hL _)
    exact congrArg (fun a => a.app (op ⦋0⦌) t)
      ((congrArg (fun g => ((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map g.op)
        hg).trans (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map_comp
        (loopedMap (SimplexCategory.δ (1 : Fin 3))).op (eqToHom hL).op))
  · refine hempty _ fun m hm => ?_
    have h := (hbox' _ m).1 hm
    fin_cases v
    · exact absurd (show f m < -C from h.2) (by linarith [(hfC m).1])
    · exact absurd rfl hv
    · exact absurd (show C < f m from h.1) (by linarith [(hfC m).2])
  · exact hface _ _ fun m => (hbox' _ m).trans
      ⟨fun h => abs_lt.2 ⟨h.1, h.2⟩, fun h => abs_lt.1 h⟩
  · exact hface _ _ fun m => (hbox' _ m).trans
      ⟨fun h => h.2, fun h => ⟨show -C - 1 < f m by linarith [(hfC m).1], h⟩⟩
  · exact hface _ _ fun m => (hbox' _ m).trans
      ⟨fun h => h.1, fun h => ⟨h, show f m < C + 1 by linarith [(hfC m).2]⟩⟩

end FusionFieldTheory
