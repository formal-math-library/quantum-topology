/-
The levels of the knot's diagram of a narrow frame whose hooks have rank one have no torsion.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.LevelTorsion
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.ClassHook
import Canon.Lemmas.FloerApplications.Signs.Levels.Proofs.LevelGroups
import Canon.Lemmas.FloerAnalysis.MINUS.RelativeGradings
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.FrameKnotComplex

/-!
# The levels of a narrow frame

On a frame of genus `d = 2 g + 1` with turns in `[1 - d, 0]` the levels `coreGrading` of the
generators of the knot's diagram lie in `[0, 2 g]`.  If at a path the two axes and the hooks of
the levels strictly between the ends of the signed knot complex have one dimension of homology
modulo every prime, then no level has torsion, and these levels give groups of all levels of the
diagram (Ozsváth and Szabó, *On knot Floer homology and lens space surgeries*, proof of
Theorem 1.2).

## Main results

* `FarFloer.LensSpace.isAddTorsionFree_lineGroup_of_hooks`: the levels at one path.
* `FarFloer.LensSpace.exists_levelGroups_of_hooks`: torsion-free groups of all levels.
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.Surgery FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensSpace

/-- The hook of moved levels is the hook moved. -/
theorem regionDim_hook_sub_const {G : Type*} {k : Type*} [Field k]
    (E : (G × ℤ →₀ k) →ₗ[k] (G × ℤ →₀ k)) (A : G → ℤ) (c s : ℤ) :
    regionDim E (fun x => A x - c) {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} =
      regionDim E A {p : ℤ × ℤ | max p.1 (p.2 - (s + c)) = 0} := by
  unfold regionDim
  rw [show KnotFloer.regionBasis (fun x => A x - c) {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} =
      KnotFloer.regionBasis A {p : ℤ × ℤ | max p.1 (p.2 - (s + c)) = 0} from
    Set.ext fun q => by
      show max q.2 (q.2 + (A q.1 - c) - s) = 0 ↔ max q.2 (q.2 + A q.1 - (s + c)) = 0
      omega]

/-- The value of a map of free modules at a point. -/
theorem apply_eq_sum_support {P Q k : Type*} [CommRing k] (φ : (P →₀ k) →ₗ[k] (Q →₀ k))
    (w : P →₀ k) (z : Q) : φ w z = ∑ q ∈ w.support, w q * φ (single q 1) z := by
  conv_lhs => rw [← Finsupp.sum_single w, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- A block of a differential that no composite leaves and re-enters squares to zero. -/
theorem block_sq_eq_zero {ι P k : Type*} [CommRing k]
    {E : (P →₀ k) →ₗ[k] (P →₀ k)} (hE : E ∘ₗ E = 0) {f : ι → P} (hf : Injective f)
    {d : (ι →₀ k) →ₗ[k] (ι →₀ k)} (hd : ∀ x y, E (single (f x) 1) (f y) = d (single x 1) y)
    (hout : ∀ x z q, q ∉ range f → E (single (f x) 1) q = 0 ∨ E (single q 1) (f z) = 0)
    (v : ι →₀ k) : d (d v) = 0 := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | single x a =>
    rw [← smul_single_one, map_smul, map_smul]
    suffices d (d (single x 1)) = 0 by rw [this, smul_zero]
    ext z
    have h0 : E (E (single (f x) 1)) (f z) = 0 :=
      congrArg (· (f z)) (LinearMap.congr_fun hE (single (f x) 1))
    rw [apply_eq_sum_support] at h0
    rw [apply_eq_sum_support, Finsupp.coe_zero, Pi.zero_apply, ← h0]
    refine Finset.sum_bij_ne_zero (fun y _ _ => f y) (fun y hy _ => ?_)
      (fun y _ _ y' _ _ h => hf h) (fun q hq hne => ?_) fun y _ _ => by rw [hd, hd]
    · rw [mem_support_iff] at hy ⊢
      rwa [hd]
    · obtain ⟨y, rfl⟩ : q ∈ range f := by
        by_contra hq'
        rcases hout x z q hq' with h | h <;> simp [h] at hne
      rw [hd, hd] at hne
      exact ⟨y, mem_support_iff.2 (left_ne_zero_of_mul hne), hne, rfl⟩

section Diagram

variable {D : PointedDiagram}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
  [Subsingleton (Fin D.k)] (i₀ : Fin D.k) {M : D.Generator → ℤ}
  (hM : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) (μ n : ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) φ n →
        μ - 2 * n = M x - M y)
  (A : AnalyticData D)
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {zp : D.Surface} (hzp : zp ∉ ⋃ k, range (D.lower k) ∪ range (D.upper k))
  {L : D.Generator → ℤ} (hL : D.IsLevel {zp} L)

include hM hzp hL in
/-- **No torsion in the levels at one path**, from a square zero complex whose axes and hooks
strictly between `c - g` and `c + g` have one dimension of homology modulo every prime. -/
theorem isAddTorsionFree_lineGroup_of_hooks (hJ : A.IsPath J) {c g : ℤ}
    (hrange : ∀ x, |L x - c| ≤ g)
    (hsquare : ∀ (R : Type) [CommRing R],
      signedKnotDifferential o J R ∘ₗ signedKnotDifferential o J R = 0)
    (haxes : ∀ (l : ℕ) [Fact l.Prime],
      regionDim (signedKnotDifferential o J (ZMod l)) (fun x => L x - c)
          {p : ℤ × ℤ | p.1 = 0} = 1 ∧
        regionDim (signedKnotDifferential o J (ZMod l)) (fun x => L x - c)
          {p : ℤ × ℤ | p.2 = 0} = 1)
    (hhook : ∀ (l : ℕ) [Fact l.Prime] (s : ℤ), |s| < g →
      regionDim (signedKnotDifferential o J (ZMod l)) (fun x => L x - c)
        {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} = 1)
    (m : ℤ) : IsAddTorsionFree (lineGroup D {zp} o J L m) := by
  classical
  have := D.finite_generator
  have := Fintype.ofFinite ↥{x : D.Generator | L x = m}
  set δ := o.signedDifferential J (IsBlockedClass D {zp}) {x | L x = m}
  have hent : ∀ (R : Type) [CommRing R] (x y : ↥{x : D.Generator | L x = m}),
      signedKnotDifferential o J R (single (x.1, 0) 1) (y.1, 0) = ((δ (single x 1) y : ℤ) : R) :=
    fun R _ x y => by
      rw [signedKnotDifferential_single_apply o J i₀ hM,
        signedKnotEntry_point o J hzp i₀ hL (x.2.trans y.2.symm), blockedDifferential_single_apply]
      simp [δ, CoherentOrientation.signedDifferential, finsum_eq_sum_of_fintype,
        Finsupp.finsetSum_apply, single_apply]
  have hfil : ∀ (R : Type) [CommRing R] (p q : D.Generator × ℤ),
      signedKnotDifferential o J R (single p 1) q ≠ 0 →
        q.2 ≤ p.2 ∧ q.2 + L q.1 ≤ p.2 + L p.1 := fun R _ p q h =>
    filtered_of_signedKnotDifferential_ne_zero o i₀ hM R A hJ hzp hL h
  have hsq : ∀ v, δ (δ v) = 0 := by
    refine block_sq_eq_zero (f := fun x : ↥{x : D.Generator | L x = m} => (x.1, (0 : ℤ)))
      (hsquare ℤ) (fun x y h => Subtype.ext (congrArg Prod.fst h))
      (fun x y => by simpa using hent ℤ x y) fun x z q hq => ?_
    by_contra! h
    have h₁ := hfil ℤ _ _ h.1
    have h₂ := hfil ℤ _ _ h.2
    have hxm : L x.1 = m := x.2
    have hzm : L z.1 = m := z.2
    obtain ⟨y, a⟩ := q
    simp only at h₁ h₂
    exact hq ⟨⟨y, show L y = m by omega⟩, Prod.ext rfl (show (0 : ℤ) = a by omega)⟩
  exact isAddTorsionFree_level_of_hooks (D := fun l => signedKnotDifferential o J (ZMod l))
    (A := L) hrange (fun l _ => hsquare (ZMod l)) (fun l => hfil (ZMod l))
    (fun l x y a b => signedKnotDifferential_translate o J i₀ hM (ZMod l) x y a b) haxes hhook
    (d := δ) hsq fun l x y => hent (ZMod l) x y

end Diagram

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {Hb H : Fin d → ℝ → ℝ}

omit [RiemannSurface S] [Nonempty S] in
/-- With turns in `[1 - d, 0]` the levels of the generators are in `[0, d - 1]`. -/
theorem coreGrading_mem_Icc
    (hbase : ∀ σ, IsCrossingTuple (range ∘ F.lower) F.core σ →
      baseTurns F.s₀ F.μ Hb σ ∈ Icc (1 - (d : ℤ)) 0)
    (v : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) :
    F.coreGrading Hb v.1 ∈ Icc 0 ((d : ℤ) - 1) := by
  obtain ⟨h₁, h₂⟩ := hbase (torusParam F.core v.1)
    (mk_mem_torus_iff.1 (by rw [mk_torusParam v.2.2]; exact v.2.1))
  exact ⟨by simp only [WindingFrame.coreGrading]; omega,
    by simp only [WindingFrame.coreGrading]; omega⟩

/-- **Groups of all levels without torsion.**  Let the knot's diagram of a narrow frame of genus
`2 g + 1` have, for generic paths, square zero complexes with one dimension on each axis, and for
every generic property some path with it whose hooks have one dimension of homology modulo every
prime.  Then the diagram has groups of all levels without torsion. -/
theorem exists_levelGroups_of_hooks
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : ∀ a b, ((F.tripleW a b).pair 0 2 (by decide)).IsKnotDiagramOf
      (Manifold.sphereOrientation 3) (fun _ => F.zPoint) K)
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H)
    (hbase : ∀ σ, IsCrossingTuple (range ∘ F.lower) F.core σ →
      baseTurns F.s₀ F.μ Hb σ ∈ Icc (1 - (d : ℤ)) 0)
    {g : ℕ} (hd : d = 2 * g + 1) (A : AnalyticData ((F.tripleW 0 0).pair 0 2 (by decide)))
    (hsquare : A.HoldsForGenericPath fun J => ∀ (o : CoherentOrientation {P | A.IsPath P}
        (torus (range ∘ ((F.tripleW 0 0).pair 0 2 (by decide)).lower))
        (torus (range ∘ ((F.tripleW 0 0).pair 0 2 (by decide)).upper)))
        (R : Type) [CommRing R],
      signedKnotDifferential o J R ∘ₗ signedKnotDifferential o J R = 0)
    (haxes : A.HoldsForGenericPath fun J => ∀ (o : CoherentOrientation {P | A.IsPath P}
        (torus (range ∘ ((F.tripleW 0 0).pair 0 2 (by decide)).lower))
        (torus (range ∘ ((F.tripleW 0 0).pair 0 2 (by decide)).upper)))
        (L : ((F.tripleW 0 0).pair 0 2 (by decide)).Generator → ℤ),
      ((F.tripleW 0 0).pair 0 2 (by decide)).IsLevel {F.zPoint} L →
      ∀ (c : ℤ) (l : ℕ) [Fact l.Prime],
        regionDim (signedKnotDifferential o J (ZMod l)) (fun x => L x - c)
            {p : ℤ × ℤ | p.1 = 0} = 1 ∧
          regionDim (signedKnotDifferential o J (ZMod l)) (fun x => L x - c)
            {p : ℤ × ℤ | p.2 = 0} = 1)
    (hhook : ∀ P, A.HoldsForGenericPath P → ∃ J, A.IsPath J ∧ P J ∧
      ∀ (t : ℤ), t ∈ Ioo 0 (2 * (g : ℤ)) → ∀ (o : CoherentOrientation {P | A.IsPath P}
        (torus (range ∘ ((F.tripleW 0 0).pair 0 2 (by decide)).lower))
        (torus (range ∘ ((F.tripleW 0 0).pair 0 2 (by decide)).upper)))
        (l : ℕ) [Fact l.Prime],
        regionDim (signedKnotDifferential o J (ZMod l)) (fun v => F.coreGrading Hb v.1)
          {p : ℤ × ℤ | max p.1 (p.2 - t) = 0} = 1) :
    ∃ (M : ℤ → Type) (_ : ∀ b, AddCommGroup (M b)), (∀ b, IsAddTorsionFree (M b)) ∧
      HasLevelGroups M ⟨(F.tripleW 0 0).pair 0 2 (by decide),
        (Set.finite_range fun _ : Fin 1 => F.zPoint).toFinset⟩ 0 := by
  classical
  let DP := (F.tripleW 0 0).pair 0 2 (by decide)
  let i₀ : Fin DP.k := (0 : Fin 1)
  have : Subsingleton (Fin DP.k) := inferInstanceAs (Subsingleton (Fin 1))
  have hz : (Set.finite_range fun _ : Fin 1 => F.zPoint).toFinset =
      ({F.zPoint} : Finset DP.Surface) :=
    Finset.ext fun x => (Set.Finite.mem_toFinset _).trans ((mem_range (x := x)).trans
      ⟨fun ⟨_, h⟩ => Finset.mem_singleton.2 h.symm, fun h => ⟨0, (Finset.mem_singleton.1 h).symm⟩⟩)
  rw [hz]
  have hv := WindingFrame.isValid_knotDiagram hK 0 0
  obtain ⟨M, A', hMA⟩ := hv.exists_isRelativeGrading
  have hM := hMA.sub_two_mul_eq
  have hR : BP.IsRigid DP ({F.zPoint} : Finset DP.Surface) :=
    hz ▸ Diag.isRigid_of_isKnotDiagramOf_sphere K DP (fun _ => F.zPoint) (hK 0 0)
  have hzp : F.zPoint ∉ ⋃ k, range (DP.lower k) ∪ range (DP.upper k) := fun h => by
    obtain ⟨k, hk | hk⟩ := mem_iUnion.1 h
    · exact F.notMem_lower (t := 1 / 4) (by norm_num) (mem_iUnion.2 ⟨k, hk⟩)
    · exact F.notMem_core (t := 1 / 4) (by norm_num) (by norm_num) (mem_iUnion.2 ⟨k, hk⟩)
  have hL : DP.IsLevel {F.zPoint} fun v => F.coreGrading Hb v.1 := isLevel_coreGrading F hW
  have hform := exists_hasLevelGroups_zero (P := ⟨DP, {F.zPoint}⟩) hR A
  have hand : ∀ {P Q}, A.HoldsForGenericPath P → A.HoldsForGenericPath Q →
      A.HoldsForGenericPath fun J => P J ∧ Q J := fun {P Q} hP hQ => by
    obtain ⟨U, hU, hd, h⟩ := A.holdsForGenericPath_forall (ι := Bool)
      (P := fun i => cond i P Q) (Bool.forall_bool.2 ⟨hQ, hP⟩)
    exact ⟨U, hU, hd, fun J hJ => ⟨h J hJ true, h J hJ false⟩⟩
  obtain ⟨J, hJ, ⟨hJform, hJsquare, hJaxes⟩, hhookJ⟩ :=
    hhook _ (hand hform (hand hsquare haxes))
  obtain ⟨o⟩ := nonempty_pointedOrientation A
  refine ⟨fun b => lineGroup DP {F.zPoint} o J (fun v => F.coreGrading Hb v.1) b,
    fun b => inferInstance, fun b => ?_, hJform o _ hL⟩
  refine isAddTorsionFree_lineGroup_of_hooks o i₀ hM A hzp hL hJ (c := (g : ℤ)) (g := (g : ℤ))
    (fun v => ?_) (fun R _ => hJsquare o R) (fun l _ => hJaxes o _ hL (g : ℤ) l)
    (fun l _ s hs => ?_) b
  · have h := coreGrading_mem_Icc hbase v
    rw [abs_le]
    exact ⟨by linarith [h.1], by have := h.2; omega⟩
  · rw [regionDim_hook_sub_const]
    rw [abs_lt] at hs
    exact hhookJ (s + g) ⟨by linarith [hs.1], by linarith [hs.2]⟩ o l

end FarFloer.LensSpace

end
