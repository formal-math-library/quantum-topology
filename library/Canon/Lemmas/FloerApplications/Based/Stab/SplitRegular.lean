/-
Split paths of regular paths on a split stabilisation of based diagrams.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.HatRegular
import Canon.Lemmas.FloerApplications.Based.REG.TorusChart.Diagram
import Canon.Lemmas.FloerApplications.Based.Stab.SplitData
import Canon.Lemmas.FloerAnalysis.Stab.AppendIndex

/-!
# Regular split paths of a split stabilisation

When the cut-off is one about the crossing, the split path of a path regular for the hat complex
is regular for that of the stabilised diagram, and gluing the crossing keeps the index.

## Main results

* `FarFloer.Based.BasedDiagram.isClassMultiplicity_iff_of_mem_baseRegion`: the base region has
  one multiplicity.
* `FarFloer.Based.IsSplitStabilisation.hasClassMaslovIndex_glueDisk_iff`: the index.
* `FarFloer.Based.IsSplitStabilisation.isHatRegular_splitPath`: regularity.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter SymmetricProductSpace HeegaardFloer FloerAnalysis FloerAnalysis.Stab

noncomputable section

namespace FarFloer.Based

namespace BasedDiagram

/-- Rewriting the number of circles keeps the base region. -/
theorem baseRegion_recount (B : BasedDiagram) {n : ℕ} (h : B.d = n) :
    (B.recount h).baseRegion = B.baseRegion := by
  subst h
  rfl

variable (D : BasedDiagram) (hk : D.k = 1) {q : D.Surface} (hq : q ∈ D.baseRegion)
  {x y : SymmetricProductSpace D.Surface D.d}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y}

include hk hq in
/-- **The base region has one multiplicity**, that at the basepoint. -/
theorem isClassMultiplicity_iff_of_mem_baseRegion (m : Fin D.k) (n : ℤ) :
    IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q φ n ↔
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n := by
  have hset : (⋃ k, range (D.lower k) ∪ range (D.upper k))ᶜ =
      offCurves (range ∘ D.lower) (range ∘ D.upper) := by
    rw [iUnion_union_distrib]
    rfl
  rw [D.baseRegion_eq hk m] at hq
  have hqo := connectedComponentIn_subset _ _ hq
  refine ⟨fun hn => CLS.hasClassMultiplicity_of_mem_connectedComponentIn
      (fun k => (D.isClosed_circles k).1) (fun k => (D.isClosed_circles k).2)
      (fun hm => (hset.ge hqo) hm) ?_ hn,
    fun hn => CLS.hasClassMultiplicity_of_mem_connectedComponentIn
      (fun k => (D.isClosed_circles k).1) (fun k => (D.isClosed_circles k).2)
      (fun hm => (hset.ge (D.w_notMem m : D.w m ∈
        offCurves (range ∘ D.lower) (range ∘ D.upper))) hm) ?_ hn⟩
  · show D.w m ∈ connectedComponentIn (⋃ k, range (D.lower k) ∪ range (D.upper k))ᶜ q
    rw [hset, ← connectedComponentIn_eq hq]
    exact mem_connectedComponentIn (D.w_notMem m)
  · show q ∈ connectedComponentIn (⋃ k, range (D.lower k) ∪ range (D.upper k))ᶜ (D.w m)
    rw [hset]
    exact hq

include hk hq in
/-- So freedom from the basepoints may be read at any point of the base region. -/
theorem isWFree_iff_of_mem_baseRegion :
    IsWFree (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => q) φ ↔
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ :=
  ⟨fun h m n => (D.isClassMultiplicity_iff_of_mem_baseRegion hk hq m n).symm.trans (h 0 n),
    fun h _ n => (D.isClassMultiplicity_iff_of_mem_baseRegion hk hq ⟨0, by omega⟩ n).trans (h _ n)⟩

include hk hq in
/-- A class is counted at a point of the base region exactly when the hat differential counts
it. -/
theorem isCounted_iff_isHatClass {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y} :
    Stab.IsCounted (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => q) φ ↔
      IsHatClass D x y φ := by
  refine ⟨fun h => ⟨fun μ => ⟨h.2.1 μ, fun e => e ▸ h.1⟩,
      (D.isWFree_iff_of_mem_baseRegion hk hq).1 h.2.2⟩,
    fun h => ⟨(h.1 1).2 rfl, fun μ => (h.1 μ).1,
      (D.isWFree_iff_of_mem_baseRegion hk hq).2 h.2⟩⟩

end BasedDiagram

namespace IsSplitStabilisation

variable {B B' : BasedDiagram} {f : OpenPartialHomeomorph B.Surface B'.Surface}
  {W : Set B'.Surface} {σ τ : Option (Fin B.d) ≃ Fin B'.d} {c : B'.Surface} {K : Set B.Surface}
  (h : IsSplitStabilisation B B' f W σ τ c K)

include h

/-- The circles of the stabilised diagram are, in some order, the new ones and the images. -/
theorem exists_perm_range :
    ∃ πl πu : Equiv.Perm (Fin (B.d + 1)),
      (∀ i, range ((B'.recount (d_eq σ)).lower i) =
        (Fin.cons (range (B'.lower (σ none))) fun k => f '' range (B.lower k) :
          _ → Set B'.Surface) (πl i)) ∧
      ∀ i, range ((B'.recount (d_eq σ)).upper i) =
        (Fin.cons (range (B'.upper (τ none))) fun k => f '' range (B.upper k) :
          _ → Set B'.Surface) (πu i) := by
  refine ⟨(((finSuccEquiv B.d).trans σ).trans (finCongr (d_eq σ))).symm,
    (((finSuccEquiv B.d).trans τ).trans (finCongr (d_eq σ))).symm, fun i => ?_, fun i => ?_⟩
  · obtain ⟨j, rfl⟩ := (((finSuccEquiv B.d).trans σ).trans (finCongr (d_eq σ))).surjective i
    rw [Equiv.symm_apply_apply]
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [BasedDiagram.recount, h.lower_old]
  · obtain ⟨j, rfl⟩ := (((finSuccEquiv B.d).trans τ).trans (finCongr (d_eq σ))).surjective i
    rw [Equiv.symm_apply_apply]
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [BasedDiagram.recount, h.upper_old]

/-- **Gluing the crossing keeps the index.** -/
theorem hasClassMaslovIndex_glueDisk_iff {x y : SymmetricProductSpace B.Surface B.d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace B.Surface B.d)}
    (hs : ∀ z, ∀ p ∈ points (u z), p ∈ f.source)
    (hu : IsWhitneyDisk (torus (range ∘ B.lower)) (torus (range ∘ B.upper)) x y u)
    (hu' : IsWhitneyDisk (torus (range ∘ (B'.recount (d_eq σ)).lower))
      (torus (range ∘ (B'.recount (d_eq σ)).upper)) (gluePoint f (x, c)) (gluePoint f (y, c))
      (glueDisk f c u)) (μ : ℤ) :
    HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ (B'.recount (d_eq σ)).lower)
        (range ∘ (B'.recount (d_eq σ)).upper)
        (Quot.mk _ ⟨_, hu'⟩ : WhitneyClass (torus (range ∘ (B'.recount (d_eq σ)).lower))
          (torus (range ∘ (B'.recount (d_eq σ)).upper)) (gluePoint f (x, c)) (gluePoint f (y, c)))
        μ ↔
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ B.lower) (range ∘ B.upper)
        (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper)) x y)
        μ := by
  set D' := B'.recount (d_eq σ)
  obtain ⟨πl, πu, hπl, hπu⟩ := h.exists_perm_range
  obtain ⟨τA, hτ0, hτ⟩ := exists_isTangentVector D'.isCurveFamily_lower (j := πl.symm 0) (p := c)
    (by rw [hπl, Equiv.apply_symm_apply]; exact h.mem_new.1)
  obtain ⟨τB, hτ0', hτ'⟩ := exists_isTangentVector D'.isCurveFamily_upper (j := πu.symm 0) (p := c)
    (by rw [hπu, Equiv.apply_symm_apply]; exact h.mem_new.2)
  rw [hπl, Equiv.apply_symm_apply, Fin.cons_zero] at hτ
  rw [hπu, Equiv.apply_symm_apply, Fin.cons_zero] at hτ'
  obtain ⟨ν, hν, -⟩ := ClassMaslov.exists_maslovIndex_family contMDiff_mk mk_eq_mk_iff
    (fun p hp => bijective_mfderiv_mk hp) B.isCurveFamily_lower B.isCurveFamily_upper
    (ContinuousMap.HomotopicWith.refl u hu)
  have h₁ := hasMaslovIndex_comp_perm πl
    (hasMaslovIndex_glueDisk h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjoint h.lower_new
      h.mem_new.1 h.mem_new.2 hτ hτ0 hτ' hτ0' (fun k => (h.circles_source k).1)
      (fun k => (h.circles_source k).2) hs hν)
  have h₂ := (hasMaslovIndex_comp_perm_iff (πu.trans πl.symm)).2 h₁
  rw [show (Fin.cons (range (B'.lower (σ none))) fun k => f '' range (B.lower k) :
        _ → Set B'.Surface) ∘ πl = range ∘ D'.lower from funext fun i => (hπl i).symm,
    show ((Fin.cons (range (B'.upper (τ none))) fun k => f '' range (B.upper k) :
        _ → Set B'.Surface) ∘ πl) ∘ (πu.trans πl.symm) = range ∘ D'.upper from
      funext fun i => by simpa using (hπu i).symm] at h₂
  have hold := DiagramClasses.existsUnique_hasClassMaslovIndex B.isCurveFamily_lower
    B.isCurveFamily_upper B.crosses
    (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper)) x y)
  have hnew := DiagramClasses.existsUnique_hasClassMaslovIndex D'.isCurveFamily_lower
    D'.isCurveFamily_upper D'.crosses
    (Quot.mk _ ⟨_, hu'⟩ : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper))
      (gluePoint f (x, c)) (gluePoint f (y, c)))
  refine ⟨fun hμ => ?_, fun hμ => ?_⟩
  · rw [hnew.unique hμ ⟨_, hu', rfl, h₂⟩]
    exact ⟨u, hu, rfl, hν⟩
  · rw [hold.unique hμ ⟨u, hu, rfl, hν⟩]
    exact ⟨_, hu', rfl, h₂⟩

variable {A : AnalyticData B} {χ : B'.Surface → ℝ} {K₁ : Set B'.Surface}
  {J : EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d)}
  (hVK : ∀ x : SymmetricProductSpace B.Surface B.d, (∃ a ∈ points x, a ∉ K) → x ∈ A.nearDiagonal)
  (hK₁ : IsCompact K₁) (hK₁W : K₁ ⊆ W) (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ)
  (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1) (hχ0 : ∀ e ∉ K₁, χ e = 0) (hχ1 : ∀ᶠ e in 𝓝 c, χ e = 1)
  (hJ : A.IsPath J)

include hVK hK₁ hK₁W hχ hχI hχ0 hχ1 hJ

/-- **The split path of a regular path is regular.** -/
theorem isHatRegular_splitPath {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hr : B.IsHatRegular p J) :
    (B'.recount (d_eq σ)).IsHatRegular p (splitPath f h.isOpen h.disjoint χ J) := by
  obtain ⟨p₀, hps, hpK, hpb, hpb'⟩ := h.exists_basePoint
  obtain ⟨φ, hφ, hφO⟩ := h.exists_crossingCoord_mem hχ1
  obtain ⟨J₀, ⟨-, -, -, hVd, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  have hpair := h.isSplitPair hVK hK₁ hK₁W hχ hχI hχ0 hχ1 hJ hps hpK
  have hpb'' : f p₀ ∈ (B'.recount (d_eq σ)).baseRegion := by
    rw [B'.baseRegion_recount]; exact hpb'
  intro x y ψ hψ
  obtain ⟨x, rfl⟩ := h.generatorEquiv.surjective x
  obtain ⟨y, rfl⟩ := h.generatorEquiv.surjective y
  intro v hv hne
  refine hpair.isRegularDisc_of_isWFree hp hp' hφ
    (fun z hz => TorusChart.exists_straightening_lower A.toNearlySymmetricData hJ hz)
    (fun z hz => TorusChart.exists_straightening_upper A.toNearlySymmetricData hJ hz)
    (K := fun s e z => Scaling.scaleToI (χ e) (Scaling.modelMap (J s z))) ?_ ?_ x.2.1 y.2.1
    (fun ψ hψ u hu hne => hr x y ψ ((B.isWFree_iff_of_mem_baseRegion h.k_eq hpb).1 hψ) u hu hne)
    (((B'.recount (d_eq σ)).isWFree_iff_of_mem_baseRegion h.k_eq' hpb'').2 hψ) hv hne
  · intro s _ q hq v τ
    exact splitPath_apply f h.isOpen h.disjoint h.contMDiffOn h.contMDiffOn_symm (χ := χ)
      (J := J) s (x := q.1) (e := q.2) ((mem_splitChart_source _ _ _).2 hq) v τ
  · intro s hs q hq z _
    show Scaling.scaleToI (χ q) (Scaling.modelMap (J s z)) = J s z
    rw [show χ q = 1 from hφO hq]
    exact Scaling.scaleToI_one (ContinuousLinearMap.ext fun v => hJ.1.1 s hs z v)
      (isUnit_scaling hVd hg hJ hs (t := 1) ⟨zero_le_one, le_rfl⟩ z).1

end IsSplitStabilisation

end FarFloer.Based

end
