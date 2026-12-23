/-
Vertices that are one closed oriented manifold lie in one component.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.FrameSimplex
import Canon.Lemmas.Bordism.Higher.ClosedVertices
import Canon.Lemmas.Bordism.Higher.ShiftEmbedding
import Canon.Lemmas.FusionFieldTheory.Closed.EquivariantHomotopy
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# The vertices of a closed oriented manifold form one component

Two vertices that are the closed manifold `M` with the orientation `o` are the ends of an edge:
the embeddings move linearly one into the other, through a further block of coordinates in which
`M` is embedded once and for all, and the two families of positive frames that the structures are
move through an equivariant homotopy, as the positive frames have trivial homotopy groups.

## Main results

* `FusionFieldTheory.exists_edge_of_isEmbedding`: the edge, with the family of embeddings.
* `FusionFieldTheory.π₀_mk_eq_of_isClosedOrientedManifold`: one component.
-/

open Bundle Module Set Function CategoryTheory Opposite Simplicial HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {n : ℕ} [NeZero n] {X Q : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- A face of an edge is a given vertex when it has its intervals and, over every point, agrees
with it on `n` linearly independent vectors. -/
theorem spatial_eq_of_forall_mem {M : Type}
    (γ : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 (fun _ => 1) 1)
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 (fun _ => 1) 0) (b : Fin 2) {c : ℝ}
    (hc : (ExtSimplex.vertex (l := 1) b).1 1 = c)
    (hI : ∀ i, (γ.1.1 i).spatial (fun _ : Fin (0 + 1) => b) = p.1.1 i)
    {Φ : (Fin 1 → ℝ) × M → (ℕ → ℝ) × (Fin n → ℝ)}
    (hγ : GraphInf.support (EuclideanSpace ℝ (Fin n)) E (γ.1.2 0) =
      range fun q => ((Φ q).1, (Φ q).2, timePoint q.1))
    (hp : GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0) = range fun m : M =>
      ((Φ (fun _ => c, m)).1, (Φ (fun _ => c, m)).2, ExtSimplex.vertex 0))
    (hmem : ∀ m : M, ∃ u : Fin n → (ℕ → ℝ) × (Fin n → ℝ), LinearIndependent ℝ u ∧ ∀ i, ∃ e,
      ((((Φ (fun _ => c, m)).1, (Φ (fun _ => c, m)).2, timePoint fun _ => c), u i), e) ∈
          γ.1.2 0 ∧
      ((((Φ (fun _ => c, m)).1, (Φ (fun _ => c, m)).2, ExtSimplex.vertex 0), u i), e) ∈
          p.1.2 0) :
    γ.spatial (fun _ : Fin (0 + 1) => b) = p := by
  have hb : timePoint (fun _ : Fin 1 => c) = ExtSimplex.vertex b := by
    rw [← timePoint_tail (ExtSimplex.vertex b)]
    refine congrArg timePoint (funext fun k => ?_)
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact hc.symm
  have hmap : ∀ s : ExtSimplex 0, ExtSimplex.map (fun _ : Fin (0 + 1) => b) s =
      ExtSimplex.vertex b := fun s => by
    rw [ExtSimplex.eq_vertex_zero s, ExtSimplex.map_vertex]
  refine Subtype.ext (Prod.ext (funext hI) (funext fun β => ?_))
  obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine graph_eq_of_forall_mem (γ.spatial fun _ : Fin (0 + 1) => b) p ?_ ?_
  · rw [hp]
    ext ⟨v, h, s⟩
    constructor
    · rintro ⟨⟨⟨⟨v', h', s'⟩, w⟩, e⟩, hz, hy⟩
      obtain ⟨q, hq⟩ := hγ.le ⟨_, hz, rfl⟩
      have ht : q.1 = fun _ => c := by
        have h1 : timePoint q.1 = ExtSimplex.vertex b :=
          (congrArg (fun y : TotalInf n 1 => y.2.2) hq).trans (hmap s')
        funext k
        obtain rfl : k = 0 := Subsingleton.elim _ _
        rw [← hc, ← h1]
        rfl
      obtain ⟨t, m⟩ := q
      subst ht
      rw [← hy]
      refine ⟨m, Prod.ext ?_ (Prod.ext ?_ (ExtSimplex.eq_vertex_zero s').symm)⟩
      · exact (congrArg (fun y : TotalInf n 1 => y.1) hq :)
      · exact (congrArg (fun y : TotalInf n 1 => y.2.1) hq :)
    · rintro ⟨m, hm⟩
      cases hm
      obtain ⟨⟨⟨y, w⟩, e⟩, hz, hy⟩ := hγ.ge (mem_range_self ((fun _ => c : Fin 1 → ℝ), m))
      obtain rfl : y = _ := hy
      refine ⟨((((Φ (fun _ => c, m)).1, (Φ (fun _ => c, m)).2, ExtSimplex.vertex 0), w), e), ?_,
        rfl⟩
      change ((((Φ (fun _ => c, m)).1, (Φ (fun _ => c, m)).2,
        ExtSimplex.map (fun _ : Fin (0 + 1) => b) (ExtSimplex.vertex 0)), w), e) ∈ γ.1.2 0
      rw [hmap, ← hb]
      exact hz
  · rintro y ⟨⟨⟨⟨v, h, s⟩, w⟩, e⟩, hz, rfl⟩
    obtain ⟨q, hq⟩ := hγ.le ⟨_, hz, rfl⟩
    have ht : q.1 = fun _ => c := by
      have h1 : timePoint q.1 = ExtSimplex.vertex b :=
        (congrArg (fun y : TotalInf n 1 => y.2.2) hq).trans (hmap s)
      funext k
      obtain rfl : k = 0 := Subsingleton.elim _ _
      rw [← hc, ← h1]
      rfl
    obtain ⟨t, m⟩ := q
    subst ht
    obtain ⟨u, hu, he⟩ := hmem m
    have hv₁ : (Φ (fun _ => c, m)).1 = v := congrArg (fun y : TotalInf n 1 => y.1) hq
    have hv₂ : (Φ (fun _ => c, m)).2 = h := congrArg (fun y : TotalInf n 1 => y.2.1) hq
    simp only [hv₁, hv₂] at he
    refine ⟨u, hu, fun i => ?_⟩
    obtain ⟨e', h1, h2⟩ := he i
    refine ⟨e', ?_, ?_⟩
    · change ((((v, h, ExtSimplex.map (fun _ : Fin (0 + 1) => b) s) : TotalInf n 1), u i), e') ∈
        γ.1.2 0
      rw [hmap, ← hb]
      exact h1
    · exact ExtSimplex.eq_vertex_zero s ▸ h2

section Manifold

variable [TopologicalSpace Q] [MulAction (Matrix.rotationGroup n) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {pr : Q → X} {φ : Q → OrthonormalFrameB n E}
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [BoundarylessManifold (𝓡∂ n) M] {o : Manifold.Orientation (𝓡∂ n) M}

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup n) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] [T2Space M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] in
/-- A face of the edge of a family of embeddings and positive frames is the given vertex when it
has its intervals, its embedding and its positive frames. -/
theorem spatial_eq_of_positiveFrames {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {L : ∀ m : M, TangentSpace (𝓡∂ n) m →ₗ[ℝ] W}
    (hP : Function.Surjective (EmbeddedFrames.proj : EmbeddedFrames o L → M)) {R : ℕ}
    {J : (Fin 1 → ℝ) → M → (Fin R → ℝ) × (Fin n → ℝ)}
    (hd : ∀ t x,
      Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J t) x))
    {T : (Fin 1 → ℝ) → W → (Fin R → ℝ) × (Fin n → ℝ)}
    (hT : ∀ t x v, mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J t) x v = T t (L x v))
    {F : C(EmbeddedFrames o L × (Fin 1 → ℝ), PositiveFrame φ)}
    {γ : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 (fun _ => 1) 1}
    (hγM : GraphInf.support (EuclideanSpace ℝ (Fin n)) E (γ.1.2 0) =
      range (fun q => (familyPoint J q).toInf))
    (hγ : ∀ z t i, (((familyPoint J (t, EmbeddedFrames.proj z)).toInf,
        extendZeroProd R n (T t (EmbeddedFrames.vec z i))),
      (⟨(F (z, t)).proj, (F (z, t)).vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ γ.1.2 0)
    (b : Fin 2) {c : ℝ} (hc : (ExtSimplex.vertex (l := 1) b).1 1 = c) {s : ℕ}
    {p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 (fun _ => 1) 0}
    {i₀ : M → (Fin s → ℝ) × (Fin n → ℝ)} {T₀ : W → (Fin s → ℝ) × (Fin n → ℝ)}
    (hI : ∀ i, (γ.1.1 i).spatial (fun _ : Fin (0 + 1) => b) = p.1.1 i)
    (hi₀ : ∀ m, extendZeroProd R n (J (fun _ => c) m) = extendZeroProd s n (i₀ m))
    (hT₀ : ∀ w, extendZeroProd R n (T (fun _ => c) w) = extendZeroProd s n (T₀ w))
    (hsupp : GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0) =
      range fun m => Total.toInf ((i₀ m).1, (i₀ m).2, ExtSimplex.vertex (0 : Fin 1)))
    (hmem : ∀ z i, ((Total.toInf ((i₀ (EmbeddedFrames.proj z)).1, (i₀ (EmbeddedFrames.proj z)).2,
        ExtSimplex.vertex (0 : Fin 1)),
          extendZeroProd s n (T₀ (EmbeddedFrames.vec (o := o) (L := L) z i))),
      (⟨(F (z, fun _ => c)).proj, (F (z, fun _ => c)).vec i⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ p.1.2 0) :
    γ.spatial (fun _ : Fin (0 + 1) => b) = p := by
  refine spatial_eq_of_forall_mem γ p b hc hI
    (Φ := fun q => extendZeroProd R n (J q.1 q.2)) hγM ?_ fun m => ?_
  · rw [hsupp]
    refine congrArg range (funext fun m => ?_)
    rw [hi₀ m]
    rfl
  · obtain ⟨z, rfl⟩ := hP m
    obtain ⟨bz, -, hbz⟩ := exists_basis_vec z rfl
    refine ⟨fun i => extendZeroProd R n (T (fun _ => c) (EmbeddedFrames.vec z i)), ?_,
      fun i => ⟨_, hγ z (fun _ => c) i, ?_⟩⟩
    · obtain ⟨G, hG, hGv⟩ : ∃ G : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (ℕ → ℝ) × (Fin n → ℝ),
          Function.Injective G ∧ ∀ v, G v = extendZeroProd R n
            (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (J fun _ => c)
              (EmbeddedFrames.proj z) v) :=
        ⟨(extendZeroProd R n).comp (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ))
            (J fun _ => c) (EmbeddedFrames.proj z)).toLinearMap,
          fun v v' h => hd _ _ (extendZeroProd_injective R n h), fun _ => rfl⟩
      let b' : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := bz
      have e : (fun i => extendZeroProd R n (T (fun _ => c) (EmbeddedFrames.vec z i))) = G ∘ b' :=
        funext fun i => ((hGv (b' i)).trans (congrArg (extendZeroProd R n)
          ((hT _ _ (bz i)).trans (congrArg (T fun _ => c) (hbz i))))).symm
      rw [e]
      exact b'.linearIndependent.map' G (LinearMap.ker_eq_bot.2 hG)
    · refine Set.mem_of_eq_of_mem ?_ (hmem z i)
      exact Prod.ext (Prod.ext (congrArg (fun v => (v.1, v.2, ExtSimplex.vertex (0 : Fin 1)))
        (hi₀ _)) (hT₀ _)) rfl

/-- **Two embeddings of one closed oriented manifold are the ends of an edge.** The edge is given
by a family of embeddings in one `ℝ^R × ℝ^n` that starts at the first and ends at the second. -/
theorem exists_edge_of_isEmbedding
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    {p p' : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj
      (op fun _ : Fin n => SimplexCategory.mk 1)) _⦋0⦌}
    {r r' : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)} {j' : M → (Fin r' → ℝ) × (Fin n → ℝ)}
    (hp : PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ p o j)
    (hp' : PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ p' o j') :
    ∃ (γ : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 (fun _ => 1) 1) (R : ℕ)
      (J : (Fin 1 → ℝ) → M → (Fin R → ℝ) × (Fin n → ℝ)),
      γ.spatial (fun _ : Fin (0 + 1) => (0 : Fin 2)) = p ∧
      γ.spatial (fun _ : Fin (0 + 1) => (1 : Fin 2)) = p' ∧
      ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡∂ n)) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) ∞
        (fun q : (Fin 1 → ℝ) × M => J q.1 q.2) ∧
      (∀ t, Function.Injective (J t)) ∧
      GraphInf.support (EuclideanSpace ℝ (Fin n)) E (γ.1.2 0) =
        range (fun q => (familyPoint J q).toInf) ∧
      (∀ m, extendZeroProd R n (J (fun _ => 0) m) = extendZeroProd r n (j m)) ∧
      (∀ m, extendZeroProd R n (J (fun _ => 1) m) = extendZeroProd r' n (j' m)) ∧
      ∀ t m i, (γ.1.1 i).b 0 (timePoint t) < (J t m).2 i ∧
        (J t m).2 i < (γ.1.1 i).a (Fin.last 1) (timePoint t) := by
  obtain ⟨hj, hinj, hdj, hsupp, hbtw, -⟩ := id hp
  obtain ⟨hj', hinj', hdj', hsupp', hbtw', -⟩ := id hp'
  obtain ⟨q, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ n) (M := M)
  let eq := EuclideanSpace.equiv (Fin q) ℝ
  let B : M → Fin q → ℝ := eq ∘ e
  have hB : ContMDiff (𝓡∂ n) 𝓘(ℝ, Fin q → ℝ) ∞ B := eq.toContinuousLinearMap.contMDiff.comp he
  have hdB : ∀ x, Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, Fin q → ℝ) B x) := fun x => by
    rw [mfderiv_comp x eq.differentiableAt.mdifferentiableAt (he.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, eq.fderiv]
    exact eq.injective.comp (hde x)
  -- the combined embedding
  let A := ((Fin r → ℝ) × (Fin n → ℝ)) × (Fin q → ℝ) × ((Fin r' → ℝ) × (Fin n → ℝ))
  let K : M → A := fun x => (j x, B x, j' x)
  have hK : ContMDiff (𝓡∂ n) 𝓘(ℝ, A) ∞ K := hj.prodMk_space (hB.prodMk_space hj')
  let D : ∀ x, TangentSpace (𝓡∂ n) x →ₗ[ℝ] A := fun x =>
    (mfderiv (𝓡∂ n) 𝓘(ℝ, A) K x).toLinearMap
  let p₁ : A →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) := ContinuousLinearMap.fst ℝ _ _
  let p₂ : A →L[ℝ] (Fin q → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let p₃ : A →L[ℝ] (Fin r' → ℝ) × (Fin n → ℝ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hd₁ : ∀ x v, mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x v = p₁ (D x v) :=
    fun x v => mfderiv_clm_comp p₁ (hK.mdifferentiableAt (by simp)) v
  have hd₂ : ∀ x v, mfderiv (𝓡∂ n) 𝓘(ℝ, Fin q → ℝ) B x v = p₂ (D x v) :=
    fun x v => mfderiv_clm_comp p₂ (hK.mdifferentiableAt (by simp)) v
  have hd₃ : ∀ x v, mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) j' x v = p₃ (D x v) :=
    fun x v => mfderiv_clm_comp p₃ (hK.mdifferentiableAt (by simp)) v
  let R := max r r'
  have hr : r ≤ R := le_max_left r r'
  have hr' : r' ≤ R := le_max_right r r'
  let V := (Fin (R + q) → ℝ) × (Fin n → ℝ)
  obtain ⟨Λ, hΛu⟩ : ∃ Λ : ℝ → A →L[ℝ] V, ∀ s u, Λ s u = (1 - s) • padProd r (R + q) n u.1 +
      s • padProd r' (R + q) n u.2.2 + (s * (1 - s)) • lastBlockProd R q n u.2.1 :=
    ⟨fun s => (1 - s) • (padProd r (R + q) n).comp p₁ + s • (padProd r' (R + q) n).comp p₃ +
      (s * (1 - s)) • (lastBlockProd R q n).comp p₂, fun _ _ => rfl⟩
  have hΛ : Continuous fun z : ℝ × A => Λ z.1 z.2 := by
    simp only [hΛu]
    exact (((continuous_const.sub continuous_fst).smul ((padProd r (R + q) n).continuous.comp
      (continuous_fst.comp continuous_snd))).add (continuous_fst.smul
        ((padProd r' (R + q) n).continuous.comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))))).add
            ((continuous_fst.mul (continuous_const.sub continuous_fst)).smul
              ((lastBlockProd R q n).continuous.comp
                (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  have hΛ0 : ∀ u, Λ 0 u = padProd r (R + q) n u.1 := fun u => by simp [hΛu]
  have hΛ1 : ∀ u, Λ 1 u = padProd r' (R + q) n u.2.2 := fun u => by simp [hΛu]
  have hΛn : ∀ s u i, (Λ s u).1 (Fin.natAdd R i) = s * (1 - s) * u.2.1 i := by
    intro s u i
    have h1 := mix_natAdd (n := n) hr 1 0 u.1 (0 : Fin q → ℝ) i
    have h3 := mix_natAdd (n := n) hr' 1 0 u.2.2 (0 : Fin q → ℝ) i
    simp only [one_smul, zero_smul, add_zero, zero_mul] at h1 h3
    simp [hΛu, h1, h3, lastBlockProd, lastBlock]
  have hkey : ∀ s u u', Λ s u = Λ s u' →
      (s = 0 ∧ u.1 = u'.1) ∨ (s = 1 ∧ u.2.2 = u'.2.2) ∨ u.2.1 = u'.2.1 := by
    intro s u u' h
    by_cases h0 : s = 0
    · subst h0
      rw [hΛ0, hΛ0] at h
      exact Or.inl ⟨rfl, padProd_injective (hr.trans (Nat.le_add_right R q)) n h⟩
    by_cases h1 : s = 1
    · subst h1
      rw [hΛ1, hΛ1] at h
      exact Or.inr (Or.inl ⟨rfl, padProd_injective (hr'.trans (Nat.le_add_right R q)) n h⟩)
    refine Or.inr (Or.inr (funext fun i => mul_left_cancel₀
      (mul_ne_zero h0 (sub_ne_zero.2 (Ne.symm h1))) ?_))
    rw [← hΛn, ← hΛn, h]
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσc : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  let J : (Fin 1 → ℝ) → M → V := fun t x => Λ (σ (t 0)) (K x)
  have hJ : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡∂ n)) 𝓘(ℝ, V) ∞
      (fun z : (Fin 1 → ℝ) × M => J z.1 z.2) := by
    have hs : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡∂ n)) 𝓘(ℝ, ℝ) ∞
        (fun z : (Fin 1 → ℝ) × M => σ (z.1 0)) :=
      (hσc.comp (contDiff_apply ℝ ℝ (0 : Fin 1))).contMDiff.comp contMDiff_fst
    simp only [J, hΛu]
    exact (((contMDiff_const.sub hs).smul
      ((padProd r (R + q) n).contMDiff.comp (hj.comp contMDiff_snd))).add
        (hs.smul ((padProd r' (R + q) n).contMDiff.comp (hj'.comp contMDiff_snd)))).add
          ((hs.mul (contMDiff_const.sub hs)).smul
            ((lastBlockProd R q n).contMDiff.comp (hB.comp contMDiff_snd)))
  have hinjJ : ∀ t, Function.Injective (J t) := fun t x x' h => by
    rcases hkey _ (K x) (K x') h with ⟨-, h1⟩ | ⟨-, h1⟩ | h1
    exacts [hinj h1, hinj' h1, hemb.injective (eq.injective h1)]
  have hdt : ∀ t x v, mfderiv (𝓡∂ n) 𝓘(ℝ, V) (J t) x v = Λ (σ (t 0)) (D x v) := fun t x v =>
    mfderiv_clm_comp (Λ (σ (t 0))) (hK.mdifferentiableAt (by simp)) v
  have hdJ : ∀ t x, Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, V) (J t) x) := by
    intro t x v v' h
    rw [hdt, hdt] at h
    rcases hkey _ _ _ h with ⟨-, h1⟩ | ⟨-, h1⟩ | h1
    · exact hdj x ((hd₁ x v).trans (h1.trans (hd₁ x v').symm))
    · exact hdj' x ((hd₃ x v).trans (h1.trans (hd₃ x v').symm))
    · exact hdB x ((hd₂ x v).trans (h1.trans (hd₂ x v').symm))
  have hbdd : Bornology.IsBounded (range fun z : (Fin 1 → ℝ) × M => (J z.1 z.2).1) := by
    refine (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod isCompact_univ).image
      (continuous_fst.comp (hΛ.comp (continuous_fst.prodMk
        (hK.continuous.comp continuous_snd))))).isBounded.subset ?_
    rintro _ ⟨⟨t, x⟩, rfl⟩
    exact ⟨(σ (t 0), x), ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      trivial⟩, rfl⟩
  have hbtwJ : ∀ t x i,
      (mixIntervals (p.1.1 i) (p'.1.1 i)).b 0 (timePoint t) < (J t x).2 i ∧
      (J t x).2 i < (mixIntervals (p.1.1 i) (p'.1.1 i)).a (Fin.last 1) (timePoint t) := by
    intro t x i
    obtain ⟨h1, h2⟩ := hbtw x i
    obtain ⟨h1', h2'⟩ := hbtw' x i
    have ht : (timePoint t).1 1 = t 0 := rfl
    have hJi : (J t x).2 i = (1 - σ (t 0)) * (j x).2 i + σ (t 0) * (j' x).2 i := by
      simp [J, hΛu, K, lastBlockProd, padProd]
    have h0 := Real.smoothTransition.nonneg (t 0)
    have h3 := Real.smoothTransition.le_one (t 0)
    rw [hJi]
    simp only [mixIntervals, ht, σ]
    rcases h0.eq_or_lt with h4 | h4
    · rw [← h4]
      refine ⟨?_, ?_⟩
      · simpa using h1
      · simpa using h2
    · constructor
      · nlinarith
      · have h2'' : (j x).2 i < (p.1.1 i).a (Fin.last 1) (ExtSimplex.vertex 0) := h2
        have h2''' : (j' x).2 i < (p'.1.1 i).a (Fin.last 1) (ExtSimplex.vertex 0) := h2'
        nlinarith
  -- the frames
  obtain ⟨eA⟩ : Nonempty (A ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ A))) := ⟨toEuclidean⟩
  let L : ∀ x, TangentSpace (𝓡∂ n) x →ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ A)) := fun x =>
    eA.toLinearEquiv.toLinearMap.comp (D x)
  have hdK : ∀ x, Function.Injective (D x) := fun x v v' h =>
    hdB x ((hd₂ x v).trans ((congrArg p₂ h).trans (hd₂ x v').symm))
  have hL : ∀ x, Function.Injective (L x) := fun x => eA.injective.comp (hdK x)
  have hLc : Continuous fun ξ : TangentBundle (𝓡∂ n) M => L ξ.1 ξ.2 :=
    eA.continuous.comp ((continuous_snd.comp
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, A)).continuous).comp
        (hK.continuous_tangentMap (by simp)))
  let sA : EuclideanSpace ℝ (Fin (finrank ℝ A)) →L[ℝ] A := eA.symm.toContinuousLinearMap
  have hLD : ∀ x v, sA (L x v) = D x v := fun x v =>
    eA.symm_apply_apply (D x v)
  obtain ⟨F₀, hF₀, hmem₀⟩ := exists_positiveFrames_of_isEmbedding (L := L) hp
    (p₁.comp sA) (p₁.comp sA).continuous fun x v =>
      (hd₁ x v).trans (congrArg p₁ (hLD x v)).symm
  obtain ⟨F₁, hF₁, hmem₁⟩ := exists_positiveFrames_of_isEmbedding (L := L) hp'
    (p₃.comp sA) (p₃.comp sA).continuous fun x v =>
      (hd₃ x v).trans (congrArg p₃ (hLD x v)).symm
  have hchart : ∀ x : M, ∃ c : OpenPartialHomeomorph M (Fin n → ℝ), x ∈ c.source := by
    intro x
    obtain ⟨c, hxc, -⟩ := Manifold.exists_openPartialHomeomorph_of_isInteriorPoint
      (I := 𝓡∂ n) (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))
      (BoundarylessManifold.isInteriorPoint (x := x)) Filter.univ_mem
    exact ⟨c.transHomeomorph (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph, hxc⟩
  have := hφ.2.1.1
  have : Nonempty (PositiveFrame φ) := ⟨PositiveFrame.ofPoint (Classical.arbitrary Q)⟩
  obtain ⟨H, hH, hH₀, hH₁⟩ := exists_equivariant_homotopy
    (EmbeddedFrames.isPrincipalBundle_proj hL hLc) hchart
    (PositiveFrame.subsingleton_homotopyGroup hφ) F₀ F₁ hF₀ hF₁
  let F : C(EmbeddedFrames o L × (Fin 1 → ℝ), PositiveFrame φ) :=
    ⟨fun z => H (z.1, projIcc (0 : ℝ) 1 zero_le_one (z.2 0)),
      H.continuous.comp (continuous_fst.prodMk
        (continuous_projIcc.comp ((continuous_apply (0 : Fin 1)).comp continuous_snd)))⟩
  have hFe : ∀ z, F (z, fun _ => (0 : ℝ)) = F₀ z ∧ F (z, fun _ => (1 : ℝ)) = F₁ z := by
    intro z
    constructor
    · change H (z, projIcc (0 : ℝ) 1 zero_le_one 0) = _
      rw [projIcc_left]
      exact hH₀ z
    · change H (z, projIcc (0 : ℝ) 1 zero_le_one 1) = _
      rw [projIcc_right]
      exact hH₁ z
  let T : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin (finrank ℝ A)) → V :=
    fun t w => Λ (σ (t 0)) (sA w)
  have hTd : ∀ t x v, mfderiv (𝓡∂ n) 𝓘(ℝ, V) (J t) x v = T t (L x v) := fun t x v =>
    (hdt t x v).trans (congrArg (Λ _) (hLD x v)).symm
  have hbox : ∀ z : (Fin 1 → ℝ) × M,
      (familyPoint J z).2 ∈ boxFamily fun i => mixIntervals (p.1.1 i) (p'.1.1 i) :=
    fun z i => ⟨((mixIntervals _ _).lt 0 _).trans (hbtwJ z.1 z.2 i).1,
      (hbtwJ z.1 z.2 i).2.trans ((mixIntervals _ _).lt (Fin.last 1) _)⟩
  obtain ⟨γ, hγI, hγM', hγ'⟩ := exists_tuple_positiveFrames hL hLc
    (fun i => mixIntervals (p.1.1 i) (p'.1.1 i)) J hJ hinjJ hdJ hbdd
    (fun z hz => absurd hz (((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint z.2).1
      BoundarylessManifold.isInteriorPoint))
    (fun t x _ i k h1 h2 => by
      exfalso
      fin_cases k
      · exact not_le.2 (hbtwJ t x i).1 h2
      · exact not_le.2 (hbtwJ t x i).2 h1)
    F fun g z t => hH g z _
  have hγM : GraphInf.support (EuclideanSpace ℝ (Fin n)) E (γ.1.2 0) =
      range (fun z => (familyPoint J z).toInf) := by
    rw [hγM', ← image_univ]
    exact congrArg _ (eq_univ_of_forall hbox)
  have hγ : ∀ z t i, (((familyPoint J (t, EmbeddedFrames.proj z)).toInf,
        extendZeroProd (R + q) n (T t (EmbeddedFrames.vec z i))),
      (⟨(F (z, t)).proj, (F (z, t)).vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈
        γ.1.2 0 := fun z t i => by
    obtain ⟨bz, -, hbz⟩ := exists_basis_vec z rfl
    have h := hγ' z t i (bz i) (hbz i) (hbox (t, EmbeddedFrames.proj z))
    rwa [hTd, hbz] at h
  have hsurj := (EmbeddedFrames.isPrincipalBundle_proj (o := o) hL hLc).surjective
  have v0 : (ExtSimplex.vertex (l := 1) 0).1 1 = (0 : ℝ) := by simp [ExtSimplex.vertex]
  have v1 : (ExtSimplex.vertex (l := 1) 1).1 1 = (1 : ℝ) := by simp [ExtSimplex.vertex]
  have s0 : σ 0 = 0 := Real.smoothTransition.zero
  have s1 : σ 1 = 1 := Real.smoothTransition.one
  have hI₀ : ∀ i, (mixIntervals (p.1.1 i) (p'.1.1 i)).spatial
      (fun _ : Fin (0 + 1) => (0 : Fin 2)) = p.1.1 i := fun i => by
    refine IntSimplex.ext (funext fun k => funext fun s => ?_)
      (funext fun k => funext fun s => ?_) <;>
    · obtain rfl := ExtSimplex.eq_vertex_zero s
      show _ + _ = _
      rw [show ExtSimplex.map (fun _ : Fin (0 + 1) => (0 : Fin 2)) (ExtSimplex.vertex 0) =
        ExtSimplex.vertex 0 from ExtSimplex.map_vertex _ _]
      simp [v0]
  have hI₁ : ∀ i, (mixIntervals (p.1.1 i) (p'.1.1 i)).spatial
      (fun _ : Fin (0 + 1) => (1 : Fin 2)) = p'.1.1 i := fun i => by
    refine IntSimplex.ext (funext fun k => funext fun s => ?_)
      (funext fun k => funext fun s => ?_) <;>
    · obtain rfl := ExtSimplex.eq_vertex_zero s
      show _ + _ = _
      rw [show ExtSimplex.map (fun _ : Fin (0 + 1) => (1 : Fin 2)) (ExtSimplex.vertex 0) =
        ExtSimplex.vertex 1 from ExtSimplex.map_vertex _ _]
      simp [v1]
  have hpad : ∀ {s : ℕ}, s ≤ R → ∀ v : (Fin s → ℝ) × (Fin n → ℝ),
      extendZeroProd (R + q) n (padProd s (R + q) n v) = extendZeroProd s n v := fun h v =>
    extendZeroProd_padProd (h.trans (Nat.le_add_right R q)) n v
  have e₀ : ∀ u, extendZeroProd (R + q) n (Λ (σ 0) u) = extendZeroProd r n u.1 := fun u => by
    rw [s0, hΛ0, hpad hr]
  have e₁ : ∀ u, extendZeroProd (R + q) n (Λ (σ 1) u) = extendZeroProd r' n u.2.2 := fun u => by
    rw [s1, hΛ1, hpad hr']
  refine ⟨γ, R + q, J,
    spatial_eq_of_positiveFrames hsurj hdJ hTd hγM hγ 0 v0 (i₀ := j) (T₀ := p₁.comp sA)
      (fun i => by rw [hγI]; exact hI₀ i) (fun m => e₀ _)
      (fun w => e₀ _) hsupp fun z i => by rw [(hFe z).1]; exact hmem₀ z i,
    spatial_eq_of_positiveFrames hsurj hdJ hTd hγM hγ 1 v1 (i₀ := j') (T₀ := p₃.comp sA)
      (fun i => by rw [hγI]; exact hI₁ i) (fun m => e₁ _)
      (fun w => e₁ _) hsupp' fun z i => by rw [(hFe z).2]; exact hmem₁ z i,
    hJ, hinjJ, hγM, fun m => e₀ _, fun m => e₁ _,
    fun t x i => by rw [hγI]; exact hbtwJ t x i⟩

/-- **The vertices that are one closed oriented manifold lie in one component.** -/
theorem π₀_mk_eq_of_isClosedOrientedManifold [SecondCountableTopology M]
    {p p' : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj
      (op fun _ : Fin n => SimplexCategory.mk 1)) _⦋0⦌}
    (hp : PBordStrGamma.IsClosedOrientedManifold pr φ p M o)
    (hp' : PBordStrGamma.IsClosedOrientedManifold pr φ p' M o) :
    SSet.π₀.mk p = SSet.π₀.mk p' := by
  obtain ⟨hφ, r, j, hj⟩ := hp
  obtain ⟨-, r', j', hj'⟩ := hp'
  obtain ⟨γ, -, -, h0, h1, -⟩ := exists_edge_of_isEmbedding hφ hj hj'
  have hδ : ∀ b : Fin 2, (fun _ : Fin (0 + 1) => b.succAbove 0) =
      fun a => (SimplexCategory.δ b).toOrderHom a := fun b => funext fun a => by
    rw [Fin.fin_one_eq_zero a]
    rfl
  refine SSet.π₀.sound (.mk γ ?_ ?_)
  · refine Eq.trans ?_ h0
    exact congrArg (fun f => StableStrTuple.spatial (m' := 0) f γ) (hδ 1).symm
  · refine Eq.trans ?_ h1
    exact congrArg (fun f => StableStrTuple.spatial (m' := 0) f γ) (hδ 0).symm

end Manifold

end FusionFieldTheory
