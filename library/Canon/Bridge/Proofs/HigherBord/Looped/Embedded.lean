import Canon.Bordism.Higher.Comparison
import Canon.Lemmas.Bordism.Higher.EmbeddedCopies
import Canon.Lemmas.Bordism.Higher.Looped.Fold

/-!
# Embeddings in folded vertices

A vertex of the bordisms in all directions has, after folding the first directions into the
ambient space, the folded manifold and the same midpoints in the last direction. A closed
manifold or bordism embedded in the folded vertex, as a fibre or as the part between the two
midpoints, comes from one so embedded in the vertex itself, as folding is injective and linear.

## Main results

* `HigherBord.PBordGamma.IsEmbeddedClosedManifold.exists_of_foldInf`
* `HigherBord.PBordGamma.IsEmbeddedBordism.exists_of_foldInf`
-/

open CategoryTheory Simplicial Opposite Set Function
open scoped Manifold ContDiff

noncomputable section

namespace HigherBord

variable {k : ℕ}

/-- Folding at the only parameter of a vertex is given by one injective linear map. -/
theorem exists_foldInf_eq_linear (r : ℕ) {c : Fin k → ExtSimplex 0 → ℝ} (hc : ∀ a s, c a s ≠ 0) :
    ∃ L : ((Fin r → ℝ) × (Fin (1 + k) → ℝ)) →L[ℝ] (Fin (k + r) → ℝ) × (Fin 1 → ℝ),
      Injective L ∧ ∀ z, foldInf c
          (Total.toInf (z.1, z.2, ExtSimplex.vertex 0)) =
        Total.toInf ((L z).1, (L z).2, ExtSimplex.vertex 0) := by
  have hc' : (fun a (_ : ExtSimplex 0) ↦ c a (ExtSimplex.vertex 0)) = c :=
    funext fun a ↦ funext fun s ↦ congrArg (c a) (ExtSimplex.ext <| funext fun i ↦ by
      have hsum := s.2
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      simp_all [ExtSimplex.vertex])
  let e : ExtSimplex 0 := ExtSimplex.vertex 0
  refine ⟨foldFamily r (fun a _ ↦ c a e) e.1, fun z w h ↦ ?_, fun z ↦ ?_⟩
  · have hz := toInf_foldFamily (fun a _ ↦ c a e) ((z.1, z.2, e) : Total r (1 + k) 0)
    have hw := toInf_foldFamily (fun a _ ↦ c a e) ((w.1, w.2, e) : Total r (1 + k) 0)
    have hzw : foldInf (fun a _ ↦ c a e)
        (Total.toInf ((z.1, z.2, e) : Total r (1 + k) 0)) = foldInf
          (fun a _ ↦ c a e) (Total.toInf ((w.1, w.2, e) : Total r (1 + k) 0)) := by
      rw [← hz, ← hw, h]
    have h' := Total.toInf_injective (foldInf_injective (fun a _ ↦ hc a _) hzw)
    exact congrArg (fun y : Total r (1 + k) 0 ↦ (y.1, y.2.1)) h'
  · have hz := toInf_foldFamily (fun a _ ↦ c a e) ((z.1, z.2, e) : Total r (1 + k) 0)
    exact (congrArg (fun c' ↦ foldInf c' _) hc'.symm).trans hz.symm

/-- An injective linear map after a map with injective differentials has injective
differentials. -/
theorem injective_mfderiv_clm_comp {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H] {EM : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] {I : ModelWithCorners ℝ EM H} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H X] (L : E →L[ℝ] E') (hL : Injective L) {f : X → E}
    {x : X} (hf : MDifferentiableAt I 𝓘(ℝ, E) f x)
    (hd : Injective (mfderiv I 𝓘(ℝ, E) f x)) :
    Injective (mfderiv I 𝓘(ℝ, E') (L ∘ f) x) := by
  rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt hf,
    mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  exact hL.comp hd

variable {c : Fin k → ExtSimplex 0 → ℝ}
  {K : (Fin (1 + k) → SimplexCategory)ᵒᵖ}
  {p : (((PBordGamma (1 + k) (1 + k)).obj (1 : ℕ)).obj K) _⦋0⦌}
  {K' : (Fin (1 + 0) → SimplexCategory)ᵒᵖ}
  {p' : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K') _⦋0⦌}

/-- A map whose folding comes from a smooth map into some `ℝ^r × ℝ` with injective differentials
comes itself from one into `ℝ^r × ℝ^(1+k)`. -/
theorem exists_eq_toInf_of_foldInf (hc : ∀ a s, c a s ≠ 0) {EM : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ EM H} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H X] {y : X → TotalInf (1 + k) 0} {r : ℕ}
    {f : X → (Fin r → ℝ) × (Fin 1 → ℝ)} (hf : ContMDiff I 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ∞ f)
    (hd : ∀ x, Injective (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) f x))
    (hy : ∀ x, _root_.HigherBord.foldInf c (y x) =
      Total.toInf ((f x).1, (f x).2, ExtSimplex.vertex 0)) :
    ∃ y' : X → (Fin r → ℝ) × (Fin (1 + k) → ℝ),
      ContMDiff I 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + k) → ℝ)) ∞ y' ∧
      (∀ x, Injective (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + k) → ℝ)) y' x)) ∧
      ∀ x, y x = Total.toInf ((y' x).1, (y' x).2, ExtSimplex.vertex 0) := by
  obtain ⟨L, hL, hLz⟩ := exists_foldInf_eq_linear r hc
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective L.toLinearMap
    (LinearMap.ker_eq_bot.2 hL)
  let v : ExtSimplex 0 := ExtSimplex.vertex 0
  have hv : ∀ s : ExtSimplex 0, s = v := fun s ↦ ExtSimplex.ext <| funext fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    simpa [v, ExtSimplex.vertex] using s.2
  let P : (Fin r → ℝ) × (Fin 1 → ℝ) →L[ℝ] (Fin (k + r) → ℝ) × (Fin 1 → ℝ) :=
    (ContinuousLinearMap.pi fun i : Fin (k + r) ↦ if h : (i : ℕ) < r then
        (ContinuousLinearMap.proj (⟨i, h⟩ : Fin r)).comp (ContinuousLinearMap.fst ℝ _ _)
      else 0).prod (ContinuousLinearMap.snd ℝ _ _)
  have hP : Injective P := fun a b hab ↦ by
    refine Prod.ext (funext fun i ↦ ?_) (congrArg Prod.snd hab :)
    simpa [P] using congrFun (congrArg Prod.fst hab) (Fin.castLE (Nat.le_add_left r k) i)
  let y' : X → (Fin r → ℝ) × (Fin (1 + k) → ℝ) := fun x ↦
    (fun i ↦ (y x).1 i, (y x).2.1)
  have heq : ∀ x, y x = Total.toInf ((y' x).1, (y' x).2, v) := fun x ↦ by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext rfl (hv _))
    by_cases hi : i < r
    · simp [Total.toInf, extendZero, y', hi]
    · have := congrFun (congrArg Prod.fst (hy x)) (i + k)
      simpa [_root_.HigherBord.foldInf, foldVec, Total.toInf, extendZero, y', hi,
        show ¬i + k < r by omega] using this
  have hLy : L ∘ y' = P ∘ f := funext fun x ↦ by
    have h := (hLz (y' x)).symm.trans ((congrArg _ (heq x).symm).trans (hy x))
    refine Prod.ext (funext fun i ↦ ?_) (congrArg (fun z ↦ z.2.1) h :)
    have := congrFun (congrArg Prod.fst h) i
    by_cases hi : (i : ℕ) < r <;> simpa [Total.toInf, extendZero, P, hi] using this
  have hy' : ContMDiff I 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + k) → ℝ)) ∞ y' := by
    refine (g.toContinuousLinearMap.contDiff.contMDiff.comp (P.contDiff.contMDiff.comp hf)).congr
      fun x ↦ ?_
    show _ = g ((P ∘ f) x)
    rw [← hLy]
    exact (LinearMap.congr_fun hg (y' x)).symm
  refine ⟨y', hy', fun x ↦ Injective.of_comp
    (f := mfderiv 𝓘(ℝ, _) 𝓘(ℝ, (Fin (k + r) → ℝ) × (Fin 1 → ℝ)) L (y' x)) ?_, heq⟩
  rw [← ContinuousLinearMap.coe_comp, ← mfderiv_comp x L.differentiableAt.mdifferentiableAt
    ((hy' x).mdifferentiableAt (by simp)), hLy]
  exact injective_mfderiv_clm_comp P hP ((hf x).mdifferentiableAt (by simp)) (hd x)

/-- Folding carries the part of a manifold over a set of last coordinates to that part of its
image. -/
theorem image_foldInf_inter_setOf (S : Set (TotalInf (1 + k) 0)) (P : ℝ → Prop) :
    foldInf c '' (S ∩ {y : TotalInf (1 + k) 0 | P (y.2.1 (Fin.addNat 0 k))}) =
      foldInf c '' S ∩ {y : TotalInf 1 0 | P (y.2.1 (Fin.addNat 0 0))} :=
  Set.image_inter_preimage _ S {y : TotalInf 1 0 | P (y.2.1 (Fin.addNat 0 0))}

/-- A closed manifold embedded over the midpoint in a folded vertex is so embedded in the vertex,
and its embedding there folds to the given one. -/
theorem PBordGamma.IsEmbeddedClosedManifold.exists_of_foldInf
    {M : Unoriented.BordismB.ClosedManifold k} {j : M.carrier → TotalInf (1 + 0) 0}
    (h : PBordGamma.IsEmbeddedClosedManifold (l := 0) p' M j) (hc : ∀ a s, c a s ≠ 0)
    (htot : PBordGamma.total p' 0 = _root_.HigherBord.foldInf c '' PBordGamma.total p 0)
    (hmid : PBordGamma.midpoint p' (Fin.addNat 0 0) 0 =
      PBordGamma.midpoint p (Fin.addNat 0 k) 0) :
    ∃ i : M.carrier → TotalInf (1 + k) 0,
      PBordGamma.IsEmbeddedClosedManifold (l := k) p M i ∧
        _root_.HigherBord.foldInf c ∘ i = j := by
  obtain ⟨r, j', hs, hi, hd, hj, hr⟩ := h
  choose y hy hyj using fun x ↦ htot.le (hr.le (mem_range_self x)).1
  obtain ⟨y', hys, hyd, hy'⟩ := exists_eq_toInf_of_foldInf hc hs hd
    fun x ↦ (hyj x).trans (hj x)
  have hji : Injective j := fun a b hab ↦ hi <| by
    rw [hj, hj] at hab
    exact congrArg (fun z : Total r (1 + 0) 0 ↦ (z.1, z.2.1)) (Total.toInf_injective hab)
  refine ⟨y, ⟨r, y', hys, fun a b hab ↦ hji ?_, hyd, hy', ?_⟩, funext hyj⟩
  · rw [← hyj a, ← hyj b, hy', hy', hab]
  · refine (foldInf_injective hc).image_injective ?_
    rw [← Set.range_comp, show _root_.HigherBord.foldInf c ∘ y = j from funext hyj, hr, htot,
      hmid]
    exact (image_foldInf_inter_setOf _ (· = PBordGamma.midpoint p (Fin.addNat 0 k) 0)).symm

/-- A bordism embedded between the midpoints in a folded vertex is so embedded in the vertex, and
its embedding there folds to the given one. -/
theorem PBordGamma.IsEmbeddedBordism.exists_of_foldInf
    {M N : Unoriented.BordismB.ClosedManifold k} {W : Unoriented.BordismB M N}
    {J : W.carrier → TotalInf (1 + 0) 0}
    (h : PBordGamma.IsEmbeddedBordism p' (Fin.addNat 0 0)
      (PBordGamma.midpoint p' (Fin.addNat 0 0) 0)
      (PBordGamma.midpoint p' (Fin.addNat 0 0) (Fin.last _)) W J) (hc : ∀ a s, c a s ≠ 0)
    (htot : PBordGamma.total p' 0 = _root_.HigherBord.foldInf c '' PBordGamma.total p 0)
    (hmid : PBordGamma.midpoint p' (Fin.addNat 0 0) 0 =
      PBordGamma.midpoint p (Fin.addNat 0 k) 0)
    (hmid' : PBordGamma.midpoint p' (Fin.addNat 0 0) (Fin.last _) =
      PBordGamma.midpoint p (Fin.addNat 0 k) (Fin.last _)) :
    ∃ I : W.carrier → TotalInf (1 + k) 0,
      PBordGamma.IsEmbeddedBordism p (Fin.addNat 0 k) (PBordGamma.midpoint p (Fin.addNat 0 k) 0)
        (PBordGamma.midpoint p (Fin.addNat 0 k) (Fin.last _)) W I ∧
          _root_.HigherBord.foldInf c ∘ I = J := by
  obtain ⟨⟨hlt, -⟩, r, J', hs, hi, hd, hJ, hr, hin, hout⟩ := h
  choose y hy hyJ using fun x ↦ htot.le (hr.le (mem_range_self x)).1
  obtain ⟨y', hys, hyd, hy'⟩ := exists_eq_toInf_of_foldInf hc hs hd
    fun x ↦ (hyJ x).trans (hJ x)
  have hJy : _root_.HigherBord.foldInf c ∘ y = J := funext hyJ
  have hJi : Injective J := fun a b hab ↦ hi <| by
    rw [hJ, hJ] at hab
    exact congrArg (fun z : Total r (1 + 0) 0 ↦ (z.1, z.2.1)) (Total.toInf_injective hab)
  refine ⟨y, ⟨PBordGamma.midpoint_lt_and_exists_cutInterval (by rw [← hmid, ← hmid']; exact hlt.ne),
    r, y', hys, fun a b hab ↦ hJi ?_, hyd, hy', ?_, ?_, ?_⟩, hJy⟩
  · rw [← hyJ a, ← hyJ b, hy', hy', hab]
  · refine (foldInf_injective hc).image_injective ?_
    rw [← Set.range_comp, hJy, hr, htot, hmid, hmid']
    exact (image_foldInf_inter_setOf _ (fun t ↦ _ ≤ t ∧ t ≤ _)).symm
  · refine (foldInf_injective hc).image_injective ?_
    rw [← Set.range_comp, ← comp_assoc, hJy, hin, htot, hmid]
    exact (image_foldInf_inter_setOf _ (· = PBordGamma.midpoint p (Fin.addNat 0 k) 0)).symm
  · refine (foldInf_injective hc).image_injective ?_
    rw [← Set.range_comp, ← comp_assoc, hJy, hout, htot, hmid']
    exact (image_foldInf_inter_setOf _
      (· = PBordGamma.midpoint p (Fin.addNat 0 k) (Fin.last _))).symm

end HigherBord
