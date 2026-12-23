/-
Edges between the objects of diffeomorphic closed oriented surfaces.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.FramingPaths
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SurfaceComparison
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SurfaceVertices
import Canon.Lemmas.Bordism.Higher.ClosedVertices
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Transport along diffeomorphisms of surfaces

An orientation-preserving diffeomorphism between two objects that are closed oriented surfaces
gives an edge between them: the embeddings move linearly one into the other through a further
block of coordinates in which the surface is embedded once and for all, with a path of framings.
The edge is the product of the moving surface with the interval of the last direction, so it is a
path of closed cells.

## Main results

* `FusionFieldTheory.exists_interpolation`: the linear motion between two embeddings.
* `FusionFieldTheory.exists_edge_of_isSurface`: the edge, with the family of embeddings.
* `FusionFieldTheory.exists_path_of_isSurface`: the path of objects.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
  {r r' : ℕ}

omit [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] in
/-- The differential of a map of a surface to a normed space followed by a linear map. -/
theorem mfderiv_continuousLinearMap_comp {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (C : F →L[ℝ] F') {K : S → F} {x : S}
    (hK : MDifferentiableAt (𝓡 2) 𝓘(ℝ, F) K x) (u : TangentSpace (𝓡 2) x) :
    mfderiv (𝓡 2) 𝓘(ℝ, F') (C ∘ K) x u = C (mfderiv (𝓡 2) 𝓘(ℝ, F) K x u) :=
  (mfderiv_comp_apply x C.mdifferentiableAt hK u).trans (DFunLike.congr_fun C.mfderiv_eq _)

/-- **Two embeddings of a closed surface are joined by a linear motion** of an embedding in a
larger space. -/
theorem exists_interpolation {e : S → (Fin r → ℝ) × (Fin 2 → ℝ)}
    {f : S → (Fin r' → ℝ) × (Fin 2 → ℝ)}
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e) (hinj : Function.Injective e)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x))
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) ∞ f) (hinjf : Function.Injective f)
    (hdf : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) f x)) :
    ∃ (N R : ℕ) (K : S → (Fin N → ℝ) × (Fin 2 → ℝ))
      (P : (Fin N → ℝ) × (Fin 2 → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin 2 → ℝ))
      (P' : (Fin N → ℝ) × (Fin 2 → ℝ) →L[ℝ] (Fin r' → ℝ) × (Fin 2 → ℝ))
      (L : ℝ → (Fin N → ℝ) × (Fin 2 → ℝ) →L[ℝ] (Fin R → ℝ) × (Fin 2 → ℝ)),
      r ≤ R ∧ r' ≤ R ∧ ContMDiff (𝓡 2) 𝓘(ℝ, (Fin N → ℝ) × (Fin 2 → ℝ)) ∞ K ∧
      (∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin N → ℝ) × (Fin 2 → ℝ)) K x)) ∧
      (∀ x, P (K x) = e x) ∧ (∀ x, P' (K x) = f x) ∧ ContDiff ℝ ∞ L ∧
      (∀ v, L 0 v = padProd r R 2 (P v)) ∧ (∀ v, L 1 v = padProd r' R 2 (P' v)) ∧
      (∀ s v, (L s v).2 = (1 - s) • (P v).2 + s • (P' v).2) ∧
      (∀ s, Function.Injective fun x => L s (K x)) ∧
      ∀ s x (u : EuclideanSpace ℝ (Fin 2)),
        L s (mfderiv (𝓡 2) 𝓘(ℝ, (Fin N → ℝ) × (Fin 2 → ℝ)) K x u) = 0 → u = 0 := by
  obtain ⟨q, b, hb, hemb, hdb⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := S)
  let A := ((Fin r → ℝ) × (Fin 2 → ℝ)) × (Fin q → ℝ) × ((Fin r' → ℝ) × (Fin 2 → ℝ))
  let eq := EuclideanSpace.equiv (Fin q) ℝ
  let ξ : A ≃L[ℝ] (Fin (finrank ℝ A) → ℝ) := toEuclidean.trans (EuclideanSpace.equiv _ ℝ)
  let ι : A →L[ℝ] (Fin (finrank ℝ A) → ℝ) × (Fin 2 → ℝ) := ξ.toContinuousLinearMap.prod 0
  let co : (Fin (finrank ℝ A) → ℝ) × (Fin 2 → ℝ) →L[ℝ] A :=
    ξ.symm.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _)
  have hco : ∀ a, co (ι a) = a := fun a => ξ.symm_apply_apply a
  let P₁ := (ContinuousLinearMap.fst ℝ _ _).comp co
  let P₂ := (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp co)
  let P₃ := (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp co)
  have hB : ContMDiff (𝓡 2) 𝓘(ℝ, Fin q → ℝ) ∞ (eq ∘ b) :=
    eq.toContinuousLinearMap.contMDiff.comp hb
  let K : S → (Fin (finrank ℝ A) → ℝ) × (Fin 2 → ℝ) := fun x => ι (e x, eq (b x), f x)
  have hK : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin (finrank ℝ A) → ℝ) × (Fin 2 → ℝ)) ∞ K :=
    ι.contMDiff.comp (he.prodMk_space (hB.prodMk_space hf))
  have hK₁ : ∀ x, P₁ (K x) = e x := fun x => congrArg Prod.fst (hco (e x, eq (b x), f x))
  have hK₂ : ∀ x, P₂ (K x) = eq (b x) := fun x =>
    congrArg (fun a : A => a.2.1) (hco (e x, eq (b x), f x))
  have hK₃ : ∀ x, P₃ (K x) = f x := fun x =>
    congrArg (fun a : A => a.2.2) (hco (e x, eq (b x), f x))
  let D : ∀ x, EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin (finrank ℝ A) → ℝ) × (Fin 2 → ℝ) := fun x =>
    mfderiv (𝓡 2) 𝓘(ℝ, (Fin (finrank ℝ A) → ℝ) × (Fin 2 → ℝ)) K x
  have hd₁ : ∀ x u, P₁ (D x u) = 0 → u = 0 := fun x u h => by
    refine hd x (Eq.trans ?_ (map_zero _).symm)
    refine Eq.trans ?_
      ((mfderiv_continuousLinearMap_comp P₁ (hK.mdifferentiableAt (by simp)) u).trans h)
    exact congrArg (fun F => mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) F x u)
      (funext hK₁).symm
  have hd₂ : ∀ x u, P₂ (D x u) = 0 → u = 0 := fun x u h => by
    have h1 : mfderiv (𝓡 2) 𝓘(ℝ, Fin q → ℝ) (eq ∘ b) x u = 0 :=
      (congrArg (fun F => mfderiv (𝓡 2) 𝓘(ℝ, Fin q → ℝ) F x u) (funext hK₂).symm).trans
        ((mfderiv_continuousLinearMap_comp P₂ (hK.mdifferentiableAt (by simp)) u).trans h)
    rw [mfderiv_comp x eq.differentiableAt.mdifferentiableAt (hb.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, eq.fderiv] at h1
    exact hdb x ((eq.map_eq_zero_iff.1 h1).trans (map_zero _).symm)
  have hd₃ : ∀ x u, P₃ (D x u) = 0 → u = 0 := fun x u h => by
    refine hdf x (Eq.trans ?_ (map_zero _).symm)
    refine Eq.trans ?_
      ((mfderiv_continuousLinearMap_comp P₃ (hK.mdifferentiableAt (by simp)) u).trans h)
    exact congrArg (fun F => mfderiv (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) F x u)
      (funext hK₃).symm
  let R₀ := max r r'
  have hr : r ≤ R₀ := le_max_left r r'
  have hr' : r' ≤ R₀ := le_max_right r r'
  obtain ⟨L, hL⟩ : ∃ L : ℝ → (Fin (finrank ℝ A) → ℝ) × (Fin 2 → ℝ) →L[ℝ]
      (Fin (R₀ + q) → ℝ) × (Fin 2 → ℝ), L = fun s =>
        (1 - s) • (padProd r (R₀ + q) 2).comp P₁ + s • (padProd r' (R₀ + q) 2).comp P₃ +
          (s * (1 - s)) • (lastBlockProd R₀ q 2).comp P₂ := ⟨_, rfl⟩
  have h0 : ∀ v, L 0 v = padProd r (R₀ + q) 2 (P₁ v) := fun v => by simp [hL]
  have h1 : ∀ v, L 1 v = padProd r' (R₀ + q) 2 (P₃ v) := fun v => by simp [hL]
  have hn : ∀ s v i, (L s v).1 (Fin.natAdd R₀ i) = s * (1 - s) * P₂ v i := by
    intro s v i
    have g1 := mix_natAdd (n := 2) hr 1 0 (P₁ v) (0 : Fin q → ℝ) i
    have g3 := mix_natAdd (n := 2) hr' 1 0 (P₃ v) (0 : Fin q → ℝ) i
    simp only [one_smul, zero_smul, add_zero, zero_mul] at g1 g3
    simp [hL, g1, g3, lastBlockProd, lastBlock]
  have hkey : ∀ s v v', L s v = L s v' → P₁ v = P₁ v' ∨ P₂ v = P₂ v' ∨ P₃ v = P₃ v' := by
    intro s v v' h
    by_cases hs : s = 0
    · subst hs
      rw [h0, h0] at h
      exact Or.inl (padProd_injective (hr.trans (Nat.le_add_right R₀ q)) 2 h)
    by_cases hs' : s = 1
    · subst hs'
      rw [h1, h1] at h
      exact Or.inr (Or.inr (padProd_injective (hr'.trans (Nat.le_add_right R₀ q)) 2 h))
    refine Or.inr (Or.inl (funext fun i => mul_left_cancel₀
      (mul_ne_zero hs (sub_ne_zero.2 (Ne.symm hs'))) ?_))
    rw [← hn, ← hn, h]
  refine ⟨_, R₀ + q, K, P₁, P₃, L, hr.trans (Nat.le_add_right _ _),
    hr'.trans (Nat.le_add_right _ _), hK,
    fun x => (injective_iff_map_eq_zero (D x)).2 fun u hu =>
      hd₂ x u ((congrArg P₂ hu).trans (map_zero _)), hK₁, hK₃, ?_, h0, h1, ?_, ?_, ?_⟩
  · rw [hL]
    fun_prop
  · intro s v
    simp [hL, lastBlockProd, padProd]
  · intro s x y h
    rcases hkey s _ _ h with h' | h' | h'
    · exact hinj ((hK₁ x).symm.trans (h'.trans (hK₁ y)))
    · exact hemb.injective (eq.injective ((hK₂ x).symm.trans (h'.trans (hK₂ y))))
    · exact hinjf ((hK₃ x).symm.trans (h'.trans (hK₃ y)))
  · intro s x u hu
    rcases hkey s (D x u) 0 (hu.trans (map_zero _).symm) with h' | h' | h'
    exacts [hd₁ x u (h'.trans (map_zero _)), hd₂ x u (h'.trans (map_zero _)),
      hd₃ x u (h'.trans (map_zero _))]

variable [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  [IsManifold (𝓡 2) ∞ S']
  {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 3 E}
  {o : Manifold.Orientation (𝓡 2) S} {o' : Manifold.Orientation (𝓡 2) S'}
  {e : S → (Fin r → ℝ) × (Fin 2 → ℝ)} {e' : S' → (Fin r' → ℝ) × (Fin 2 → ℝ)}

/-- **An orientation-preserving diffeomorphism of surfaces gives an edge between their
objects**, the product of a moving embedding with the last interval, whose coordinates of the
plane move on segments. -/
theorem exists_edge_of_isSurface
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    {p p' : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    (hp : IsSurface φ p o e) (hp' : IsSurface φ p' o' e') (h : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S')
    (ho : o.Preserves o' h) :
    ∃ (σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌) (R : ℕ)
      (H : (Fin 1 → ℝ) → S → (Fin R → ℝ) × (Fin 2 → ℝ)) (g : (Fin 1 → ℝ) × S × ℝ → X)
      (A : ∀ q, ((Fin R → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g q)),
      (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)).δ 1 σ = p ∧
      (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)).δ 0 σ = p' ∧ IsBetween σ ∧
      (σ.1.1 = fun i => mixIntervals (p.1.1 i) (p'.1.1 i)) ∧
      ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) ∞
        (fun z : (Fin 1 → ℝ) × S => H z.1 z.2) ∧
      (∀ t, Function.Injective (H t)) ∧
      Bornology.IsBounded (range fun z : (Fin 1 → ℝ) × S => (H z.1 z.2).1) ∧
      (∀ t x, ∀ i : Fin 3, (i : ℕ) < 2 →
        (σ.1.1 i).b 0 (timePoint t) < (withHeight R (H t x, 0)).2 i ∧
          (withHeight R (H t x, 0)).2 i < (σ.1.1 i).a (Fin.last _) (timePoint t)) ∧
      σ.1.2 0 = productGraph H σ.1.1 g A ∧
      (∀ x, extendZeroProd R 2 (H (fun _ => 0) x) = extendZeroProd r 2 (e x)) ∧
      (∀ x, extendZeroProd R 2 (H (fun _ => 1) x) = extendZeroProd r' 2 (e' (h x))) ∧
      (∀ t x, (H t x).2 = (1 - Real.smoothTransition (t 0)) • (e x).2 +
        Real.smoothTransition (t 0) • (e' (h x)).2) ∧
      Continuous (fun w : ((Fin 1 → ℝ) × S × ℝ) × (((Fin R → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g w.1) (A w.1 w.2)) ∧
      ∀ t c, IsFraming φ o (H t) (fun x => g (t, x, c)) fun x => A (t, x, c) := by
  obtain ⟨he, hinj, hd, hI, g, A, hg, hA, hfr, hG⟩ := hp
  obtain ⟨he', hinj', hd', hI', g', A', hg', hA', hfr', hG'⟩ := hp'
  have hdh : ∀ x, Function.Bijective (mfderiv (𝓡 2) (𝓡 2) h x) := fun x => by
    obtain ⟨T, hT, -⟩ := (Manifold.Orientation.preserves_iff o o' h).1 ho x
    rw [show (⇑(mfderiv (𝓡 2) (𝓡 2) h x)) = T from funext fun v => (hT v).symm]
    exact T.bijective
  have hde' : ∀ x u, mfderiv (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) (e' ∘ h) x u =
      mfderiv (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) e' (h x)
        (mfderiv (𝓡 2) (𝓡 2) h x u) := fun x u =>
    mfderiv_comp_apply x (he'.mdifferentiableAt (by simp))
      (h.contMDiff.mdifferentiableAt (by simp)) u
  obtain ⟨N, R, K, P, P', L, hr, hr', hK, hdK, hP, hP', hL, hL0, hL1, hL2, hinjL, hkill⟩ :=
    exists_interpolation he hinj hd (he'.comp h.contMDiff) (hinj'.comp h.injective)
      fun x u u' huu => (hdh x).1 (hd' _ ((hde' x u).symm.trans (huu.trans (hde' x u'))))
  have hcomp : ∀ {k : ℕ} (C : (Fin N → ℝ) × (Fin 2 → ℝ) →L[ℝ] (Fin k → ℝ) × (Fin 2 → ℝ)),
      Continuous fun w : (S × ℝ) × (((Fin N → ℝ) × (Fin 2 → ℝ)) × ℝ) => (C w.2.1, w.2.2) :=
    fun C => by fun_prop
  obtain ⟨gp, Ap, hgp, hAp, hfrp, hendp⟩ := exists_framingPath hφ hK hdK (o := o)
    (g₀ := g) (A₀ := fun q => (A q).comp (P.toLinearMap.prodMap LinearMap.id))
    (g₁ := fun q => g' (h q.1, q.2))
    (A₁ := fun q => (A' (h q.1, q.2)).comp (P'.toLinearMap.prodMap LinearMap.id))
    (hA.comp (continuous_fst.prodMk (hcomp P)))
    (hA'.comp (((h.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst)).prodMk (hcomp P')))
    (fun c => (hfr c).comp_clm contMDiff_id (Manifold.Orientation.Preserves.id o) he hK P hP)
    fun c => (hfr' c).comp_clm h.contMDiff ho he' hK P' hP'
  obtain ⟨Pt, hPt, hPtL⟩ := exists_surfaceTransfer o hK hdK hL.continuous hkill
  let s : (Fin 1 → ℝ) → ℝ := fun t => Real.smoothTransition (t 0)
  have hs : ContDiff ℝ ∞ s :=
    Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ (0 : Fin 1))
  let H : (Fin 1 → ℝ) → S → (Fin R → ℝ) × (Fin 2 → ℝ) := fun t x => L (s t) (K x)
  have hH : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) ∞
      (fun z : (Fin 1 → ℝ) × S => H z.1 z.2) :=
    ((hL.comp hs).contMDiff.comp contMDiff_fst).clm_apply (hK.comp contMDiff_snd)
  have hdH : ∀ t x u, mfderiv (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) (H t) x u =
      L (s t) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin N → ℝ) × (Fin 2 → ℝ)) K x u) := fun t x u =>
    mfderiv_continuousLinearMap_comp (L (s t)) (hK.mdifferentiableAt (by simp)) u
  let T : (Fin 1 → ℝ) × S × ℝ → ℝ × S × ℝ := fun z => (s z.1, z.2)
  let G : (Fin 1 → ℝ) × S × ℝ → X := gp ∘ T
  let B : ∀ z, ((Fin R → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (G z) := fun z =>
    (Ap (T z)).comp ((Pt (s z.1, z.2.1)).toLinearMap.prodMap LinearMap.id)
  have hBL : ∀ z (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      B z (L (s z.1) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin N → ℝ) × (Fin 2 → ℝ)) K z.2.1 u), c) =
        Ap (T z) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin N → ℝ) × (Fin 2 → ℝ)) K z.2.1 u, c) := fun z u c =>
    congrArg (fun v => Ap (T z) (v, c)) (hPtL _ _ u)
  have hsc : Continuous s := hs.continuous
  have hT : Continuous T := (hsc.comp continuous_fst).prodMk continuous_snd
  let I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 1 := fun i => mixIntervals (p.1.1 i) (p'.1.1 i)
  have hbtw : ∀ t x (i : Fin 3) (k : Fin 2),
      ((p.1.1 i).b 0 (ExtSimplex.vertex 0) < (e x).2 k ∧
        (e x).2 k < (p.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0)) →
      ((p'.1.1 i).b 0 (ExtSimplex.vertex 0) < (e' (h x)).2 k ∧
        (e' (h x)).2 k < (p'.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0)) →
      (I i).b 0 (timePoint t) < (H t x).2 k ∧
        (H t x).2 k < (I i).a (Fin.last _) (timePoint t) := by
    rintro t x i k ⟨h1, h2⟩ ⟨h1', h2'⟩
    have hv : (H t x).2 k = (1 - s t) * (e x).2 k + s t * (e' (h x)).2 k := by
      change (L (s t) (K x)).2 k = _
      rw [hL2, hP, hP']
      rfl
    have ht : (timePoint t).1 1 = t 0 := rfl
    have h0 := Real.smoothTransition.nonneg (t 0)
    have h3 := Real.smoothTransition.le_one (t 0)
    rw [hv]
    simp only [I, mixIntervals, ht, s]
    rcases h0.eq_or_lt with h4 | h4
    · rw [← h4]
      constructor <;> simpa
    · constructor <;> nlinarith
  have hbdd : Bornology.IsBounded (range fun z : (Fin 1 → ℝ) × S => (H z.1 z.2).1) := by
    refine (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod isCompact_univ).image
      (continuous_fst.comp ((hL.continuous.comp continuous_fst).clm_apply
        (hK.continuous.comp continuous_snd)))).isBounded.subset ?_
    rintro _ ⟨⟨t, x⟩, rfl⟩
    exact ⟨(s t, x), ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, trivial⟩,
      rfl⟩
  have hBc : Continuous fun w : ((Fin 1 → ℝ) × S × ℝ) × (((Fin R → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (G w.1) (B w.1 w.2) :=
    hAp.comp ((hT.comp continuous_fst).prodMk
      (((hPt.comp (((hsc.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_snd)).comp continuous_fst)).clm_apply
          (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)))
  obtain ⟨σ, hσI, hσG, hσb⟩ := exists_surfaceSimplex (H := H) hH (fun t => hinjL (s t))
    (fun t x u u' huu => by
      rw [hdH, hdH] at huu
      refine sub_eq_zero.1 (hkill (s t) x (u - u') ?_)
      exact (congrArg (L (s t)) (map_sub _ u u')).trans
        ((map_sub _ _ _).trans (sub_eq_zero.2 huu)))
    I hbdd (fun t x => hbtw t x 0 0 (hI x).1 (hI' (h x)).1)
    (fun t x => hbtw t x 1 1 (hI x).2 (hI' (h x)).2) (g := G) (hgp.comp hT) B hBc
    fun z u c hz => (hfrp _ _).eq_zero z.2.1 u c ((hBL z u c).symm.trans
      ((congrArg (fun v => B z (v, c)) (hdH _ _ u)).symm.trans hz))
  have hσG' : σ.1.2 0 = productGraph H σ.1.1 G B := by rw [hσI]; exact hσG
  have hv : ∀ b : Fin 2, timePoint (fun _ : Fin 1 => ((b : ℕ) : ℝ)) = ExtSimplex.vertex b := by
    intro b
    rw [← timePoint_tail (ExtSimplex.vertex b)]
    refine congrArg timePoint (funext fun k => ?_)
    obtain rfl : k = 0 := Subsingleton.elim _ _
    fin_cases b <;> simp [ExtSimplex.vertex]
  have hface : ∀ j b : Fin 2, (SimplexCategory.δ j).toOrderHom 0 = b →
      ExtSimplex.map (SimplexCategory.δ j).toOrderHom (timePoint 0) =
        timePoint (fun _ : Fin 1 => ((b : ℕ) : ℝ)) := fun j b hb => by
    rw [hv, ExtSimplex.eq_vertex_zero (timePoint _), ExtSimplex.map_vertex, hb]
  have s0 : s (fun _ => 0) = 0 := Real.smoothTransition.zero
  have s1 : s (fun _ => 1) = 1 := Real.smoothTransition.one
  refine ⟨σ, R, H, G, B, ?_, ?_, hσb, hσI, hH, fun t => hinjL (s t), hbdd, fun t x i hi => ?_, hσG',
    fun x => ?_, fun x => ?_,
    fun t x => (hL2 (s t) (K x)).trans (by rw [hP, hP']; rfl), hBc, fun t c => ?_⟩
  · refine eq_of_productGraph hσG' 1 (fun _ => 0)
      ((hface 1 0 rfl).trans (congrArg timePoint (funext fun _ => Nat.cast_zero))) ?_ ?_
    · rw [hσI]
      refine funext fun i => IntSimplex.ext (funext fun k => funext fun t => ?_)
        (funext fun k => funext fun t => ?_) <;>
      · obtain rfl := ExtSimplex.eq_vertex_zero t
        show _ + _ = _
        rw [show ExtSimplex.map (SimplexCategory.δ 1).toOrderHom (ExtSimplex.vertex 0) =
          ExtSimplex.vertex 0 from ExtSimplex.map_vertex _ _]
        simp [ExtSimplex.vertex]
    · have hH0 : H (fun _ => 0) = fun x => padProd r R 2 (e (id x)) := funext fun x =>
        (congrArg (fun a => L a (K x)) s0).trans ((hL0 _).trans (congrArg _ (hP x)))
      rw [hH0]
      refine (productGraph_comp (padProd r R 2) (extendZeroProd_padProd hr 2) he contMDiff_id
        Function.surjective_id (fun x v => ⟨v, by rw [mfderiv_id]; rfl⟩) p.1.1
        (g' := fun q => g q.2) (A' := fun q => A q.2) ?_).trans hG.symm
      rintro ⟨t, x, τ⟩ u c
      have h1 : P (mfderiv (𝓡 2) 𝓘(ℝ, (Fin N → ℝ) × (Fin 2 → ℝ)) K x u) =
          mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x u :=
        (mfderiv_continuousLinearMap_comp P (hK.mdifferentiableAt (by simp)) u).symm.trans
          (congrArg (fun F => mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) F x u) (funext hP))
      have h2 : padProd r R 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x u) =
          L (s fun _ => 0) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin N → ℝ) × (Fin 2 → ℝ)) K x u) :=
        (congrArg (padProd r R 2) h1).symm.trans
          ((hL0 _).symm.trans (congrArg (fun a => L a _) s0.symm))
      refine (congrArg (fun v => TotalSpace.mk' _ (G (_, x, τ)) (B (_, x, τ) (v, c))) h2).trans ?_
      refine (congrArg (TotalSpace.mk' _ _) (hBL (_, x, τ) u c)).trans ?_
      refine (congrArg (fun a => TotalSpace.mk' _ (gp (a, x, τ)) (Ap (a, x, τ) (_, c))) s0).trans
        ((hendp x τ u c).1.trans ?_)
      exact congrArg (fun v => TotalSpace.mk' _ (g (x, τ)) (A (x, τ) (v, c))) h1
  · refine eq_of_productGraph hσG' 0 (fun _ => 1)
      ((hface 0 1 rfl).trans (congrArg timePoint (funext fun _ => Nat.cast_one))) ?_ ?_
    · rw [hσI]
      refine funext fun i => IntSimplex.ext (funext fun k => funext fun t => ?_)
        (funext fun k => funext fun t => ?_) <;>
      · obtain rfl := ExtSimplex.eq_vertex_zero t
        show _ + _ = _
        rw [show ExtSimplex.map (SimplexCategory.δ 0).toOrderHom (ExtSimplex.vertex 0) =
          ExtSimplex.vertex 1 from ExtSimplex.map_vertex _ _]
        simp [ExtSimplex.vertex]
    · have hH1 : H (fun _ => 1) = fun x => padProd r' R 2 (e' (h x)) := funext fun x =>
        (congrArg (fun a => L a (K x)) s1).trans ((hL1 _).trans (congrArg _ (hP' x)))
      rw [hH1]
      refine (productGraph_comp (padProd r' R 2) (extendZeroProd_padProd hr' 2) he' h.contMDiff
        h.surjective (fun x => (hdh x).2) p'.1.1
        (g' := fun q => g' q.2) (A' := fun q => A' q.2) ?_).trans hG'.symm
      rintro ⟨t, x, τ⟩ v c
      obtain ⟨u, rfl⟩ := (hdh x).2 v
      have h1 : P' (mfderiv (𝓡 2) 𝓘(ℝ, (Fin N → ℝ) × (Fin 2 → ℝ)) K x u) =
          mfderiv (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) e' (h x)
            (mfderiv (𝓡 2) (𝓡 2) h x u) :=
        (mfderiv_continuousLinearMap_comp P' (hK.mdifferentiableAt (by simp)) u).symm.trans
          ((congrArg (fun F => mfderiv (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) F x u)
            (funext hP' : ⇑P' ∘ K = e' ∘ h)).trans (hde' x u))
      have h2 : padProd r' R 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) e' (h x)
          (mfderiv (𝓡 2) (𝓡 2) h x u)) =
          L (s fun _ => 1) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin N → ℝ) × (Fin 2 → ℝ)) K x u) :=
        (congrArg (padProd r' R 2) h1).symm.trans
          ((hL1 _).symm.trans (congrArg (fun a => L a _) s1.symm))
      refine (congrArg (fun w => TotalSpace.mk' _ (G (_, x, τ)) (B (_, x, τ) (w, c))) h2).trans ?_
      refine (congrArg (TotalSpace.mk' _ _) (hBL (_, x, τ) u c)).trans ?_
      refine (congrArg (fun a => TotalSpace.mk' _ (gp (a, x, τ)) (Ap (a, x, τ) (_, c))) s1).trans
        ((hendp x τ u c).2.trans ?_)
      exact congrArg (fun w => TotalSpace.mk' _ (g' (h x, τ)) (A' (h x, τ) (w, c))) h1
  · rw [hσI]
    fin_cases i
    · rw [withHeight_snd]
      exact hbtw t x 0 0 (hI x).1 (hI' (h x)).1
    · rw [withHeight_snd]
      exact hbtw t x 1 1 (hI x).2 (hI' (h x)).2
    · exact absurd hi (by simp)
  · exact ((congrArg (fun a => extendZeroProd R 2 (L a (K x))) s0).trans
      (congrArg (extendZeroProd R 2) ((hL0 _).trans (congrArg _ (hP x))))).trans
        (extendZeroProd_padProd hr 2 _)
  · exact ((congrArg (fun a => extendZeroProd R 2 (L a (K x))) s1).trans
      (congrArg (extendZeroProd R 2) ((hL1 _).trans (congrArg _ (hP' x))))).trans
        (extendZeroProd_padProd hr' 2 _)
  · have hτ : Continuous fun x : S => ((t, x, c) : (Fin 1 → ℝ) × S × ℝ) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_const)
    refine ⟨(hgp.comp hT).comp hτ,
      hBc.comp ((hτ.comp continuous_fst).prodMk continuous_snd), fun x b hb => ?_⟩
    obtain ⟨y, hy⟩ := (hfrp (s t) c).2.2 x b hb
    refine ⟨y, fun i => Eq.trans (congrArg (TotalSpace.mk' _ _) ?_) (hy i)⟩
    fin_cases i
    · exact (congrArg (fun v => B (t, x, c) (v, 0)) (hdH t x _)).trans (hBL (t, x, c) _ 0)
    · exact (congrArg (fun v => B (t, x, c) (v, 0)) (hdH t x _)).trans (hBL (t, x, c) _ 0)
    · exact congrArg (fun v => Ap (T (t, x, c)) (v, (1 : ℝ))) (map_zero (Pt (s t, x)))

/-- **An orientation-preserving diffeomorphism of surfaces gives a path between their objects**
in the closed cells. -/
theorem exists_path_of_isSurface
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    {p p' : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    (hp : IsSurface φ p o e) (hp' : IsSurface φ p' o' e') (h : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S')
    (ho : o.Preserves o' h) :
    ∃ γ : Δ[1] ⟶ (closedCells 2 (n := 1) (oriented E)).obj (op (zeroIndex 1)),
      intervalVertex 0 ≫ γ = SSet.const (surfaceObj p hp.hasUnitFaces) ∧
      intervalVertex 1 ≫ γ = SSet.const (surfaceObj p' hp'.hasUnitFaces) := by
  obtain ⟨σ, -, -, -, -, h₀, h₁, hσ, -⟩ := exists_edge_of_isSurface hφ hp hp' h ho
  obtain ⟨γ, -, -, hγ₀, hγ₁⟩ :=
    exists_closedPath_of_avoids hσ.avoidsIntervals hp.hasUnitFaces hp'.hasUnitFaces h₀ h₁
  exact ⟨γ, hγ₀, hγ₁⟩

end FusionFieldTheory
