/-
Lemmas only: the top of two small waves is a cycle of the signed hat differential.
-/
import Canon.Lemmas.FloerApplications.Based.GLUA.EndsReduction
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.BandPairBigons
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.BigonUnit
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.TriangleSystems
import Canon.Lemmas.FloerApplications.Signs.Cycle.Proofs.PointTwist
import Canon.Lemmas.FloerApplications.Signs.RatioSign
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.HatClasses
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.Pair
import Canon.Lemmas.FloerApplications.Based.Sutured.NotTaut.Proofs.PolygonPersistence
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Nonempty
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.Bigon

/-!
# The top of two waves is a signed cycle

Near the complex structure each of the two bigons from the top in every band counts one orbit.
A twist of a coherent system at a point of one lens in every band makes their signs opposite.  As
there are finitely many twists, one of them works at some paths of every generic set arbitrarily
near the complex structure, so the system can be chosen before the paths (Ozsváth and Szabó,
Proposition 9.4).

## Main results

* `FarFloer.Based.Isotopy.IsBandPair.exists_system_cycle`: for band pairs.
* `FarFloer.Based.Isotopy.exists_system_topCycle`: for two waves.
-/

open Set Filter Topology Function Finsupp HeegaardFloer Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Based.Isotopy

open FloerAnalysis FloerAnalysis.Isotopy

variable {D : BasedDiagram} {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- Near every path of the data each generic set has a path. -/
theorem exists_mem_of_holdsForGenericPath (A : AnalyticData D)
    {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop}
    (hP : A.HoldsForGenericPath P)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (h₀ : A.IsPath J₀)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (hO : O ∈ 𝓝 J₀) : ∃ J ∈ O, A.IsPath J ∧ P J := by
  obtain ⟨U, -, hd, hUP⟩ := hP
  obtain ⟨O', hO'O, hO', hJ₀⟩ := mem_nhds_iff.1 hO
  obtain ⟨J, hJU, hJO⟩ := hd.exists_mem_open (hO'.preimage continuous_subtype_val)
    ⟨⟨J₀, A.nearlySymmetricPaths_eq.ge h₀⟩, hJ₀⟩
  exact ⟨J.1, hO'O hJO, A.nearlySymmetricPaths_eq.le J.2, hUP J hJU⟩

/-- At a path of the data a hat class from a choice of tops that has a disc has a lens as its
domain. -/
theorem IsBandPair.exists_lens_of_mem_moduli (A : AnalyticData D) {R : PairRealisation D}
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) {y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (R.generator fun _ => true).1 y.1} (hφ : IsHatClass D _ y φ) {o}
    (ho : o ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (R.generator fun _ => true).1 y.1 φ) :
    ∃ c : Fin D.d × Bool, y = R.generator (update (fun _ => true) c.1 false) ∧
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ ((R.table.region c).indicator 1) := by
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  obtain ⟨v, hv, -⟩ := id ho
  obtain ⟨f, hf⟩ := exists_isDomain φ
  exact exists_eq_lens (R := R) hf ((hφ.1 1).2 rfl)
    (fun m => ((hf _ (D.w_notMem m) 0).1 ((hφ.2 m 0).2 rfl)).symm)
    fun q hq => GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hv hq
      ((hf q hq _).2 rfl)

/-- **The top of a band pair is a cycle** of some system, chosen before the paths: some path in
every generic set and every neighbourhood of the complex structure. -/
theorem IsBandPair.exists_system_cycle (h : IsBandPair D G) (A : AnalyticData D)
    (θ : ↥(univ : Set D.Generator))
    (hθ : θ.1.1 = SymmetricProductSpace.mk fun k => G k (0, 0)) :
    ∃ o : Systems A, ∀ Good, A.HoldsForGenericPath Good →
      ∀ O ∈ 𝓝 (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)),
        ∃ J ∈ O, A.IsPath J ∧ Good J ∧ hatSigned o J (single θ 1) = 0 := by
  classical
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have := D.finite_generator
  have : Nonempty (Fin D.k) := by
    obtain ⟨p, hp⟩ := (nonempty_iff_ne_empty.2 fun he => by
      have := FloerAnalysis.dense_compl_iUnion_range D.isCurveFamily_lower
      rw [he] at this
      exact empty_ne_univ (this.closure_eq ▸ closure_empty.symm) :
      ((⋃ i, range (D.lower i))ᶜ).Nonempty)
    exact ⟨(D.lower_component p hp).exists.choose⟩
  obtain ⟨o₀⟩ : Nonempty (Systems A) := by
    obtain ⟨F, hF⟩ := Orientation.exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper
      D.transverse (fun k => contMDiff_circle_angle (D.lower_isSmoothEmbedding k))
      fun k => contMDiff_circle_angle (D.upper_isSmoothEmbedding k)
    exact Orientation.nonempty_coherentOrientation hF fun _ hJ => isTamedPath_of_isPath hJ
  obtain ⟨R, hR⟩ := h.exists_pairRealisation
  set F : Fin D.d × Bool → D.Surface → ℤ := fun c => (R.table.region c).indicator 1
  set Y : Fin D.d → ↥(univ : Set D.Generator) := fun i =>
    ⟨R.generator (update (fun _ => true) i false), mem_univ _⟩
  obtain rfl : θ = ⟨R.generator fun _ => true, mem_univ _⟩ := Subtype.ext (Subtype.ext (hθ.trans
    (congrArg SymmetricProductSpace.mk (funext fun k =>
      ((hR (k, true)).1.trans (by simp [Isotopy.cornerAngle])).symm))))
  choose hflat hclass hpoly using fun c => h.exists_bigon hR c
  choose ψ hψ hψμ using hclass
  choose p hp using fun i => R.table.region_nonempty (i, true)
  have hpo : ∀ i, p i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun i =>
    RegionTable.mem_offCurves (R.table.region_mem _) (hp i)
  set z := D.w (Classical.arbitrary (Fin D.k))
  have hFw : ∀ c m, F c (D.w m) = 0 := fun c m =>
    indicator_of_notMem (fun hm => disjoint_left.1 (R.table.disjoint_marked c) hm
      (mem_range_self m)) _
  have hFp : ∀ c i, F c (p i) = if c = (i, true) then 1 else 0 := fun c i => by
    by_cases hc : c = (i, true)
    · rw [if_pos hc, hc]
      exact indicator_of_mem (hp i) _
    · rw [if_neg hc]
      exact indicator_of_notMem (fun hm => hc (R.table.region_eq hm (hp i))) _
  -- the finitely many twists
  choose tw htw using fun t : Fin D.d → ℤˣ => FarFloer.Signs.exists_orientation_twist_at_points
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses o₀ hpo
    (z := z) (D.w_notMem _) t
  by_contra hno
  simp only [not_exists, not_forall] at hno
  choose Good hGood O hO hbad using fun t => hno (tw t)
  have hev : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      ∀ c, (⋃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
            (R.generator fun _ => true).1 (Y c.1).1.1)
          (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (F c)),
        unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (R.generator fun _ => true).1 (Y c.1).1.1 φ).ncard = 1 :=
    eventually_all.2 fun c => eventually_ncard_eq_one_of_below A (hψ c) (hFw c) (hψμ c) (hflat c)
      (Or.inl (hpoly c))
  obtain ⟨W, hW, hWev⟩ := Filter.Eventually.exists_mem hev
  obtain ⟨V, hV, hVW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hW
  have hgen := A.toNearlySymmetricData.holdsForGenericPath_forall
    (ι := Option (Fin D.d → ℤˣ)) (P := fun o => o.elim (HasOrbitSigns A) Good) fun o => by
      cases o with
      | none =>
        exact NearlySymmetricData.HoldsForGenericPath.mono
          (holdsForGenericPath_diskSign_eq_one_or A) fun J hJ o => hJ _ (fun _ h => h) o
      | some t => exact hGood t
  obtain ⟨J, ⟨hJV, hJO⟩, hJp, hJg⟩ := exists_mem_of_holdsForGenericPath A hgen
    A.toNearlySymmetricData.isPath_complexStructurePath
    (inter_mem hV (iInter_mem.2 fun t => hO t))
  have hJ1 := hWev J (hVW ⟨hJV, hJp⟩)
  have hsign : HasOrbitSigns A J := hJg none
  choose orb horb using fun c => ncard_eq_one.1 (hJ1 c)
  choose cls hcls hmem using fun c => mem_iUnion₂.1 ((horb c).ge (mem_singleton (orb c)))
  have hhat : ∀ c, IsHatClass D _ _ (cls c) := fun c =>
    isHatClass_of_isDomain (hψ c) (hψμ c) (hFw c) (hcls c)
  have hu : ∀ c, IsUnit (o₀.diskSign J (cls c) (orb c)) := fun c =>
    Int.isUnit_iff.2 (hsign o₀ _ _ (cls c) (((hhat c).1 1).2 rfl) (orb c) (hmem c))
  choose u hu' using hu
  set t : Fin D.d → ℤˣ := fun i => -(u (i, true) * u (i, false))
  refine hbad t J ⟨mem_iInter.1 hJO t, hJp, hJg (some t), ?_⟩
  -- the signs of the twisted system
  have hratio : ∀ c, (tw t).diskSign J (cls c) (orb c) =
      ↑((if c.2 then t c.1 else 1) * u c) := fun c => by
    rw [Signs.diskSign_eq_mul_of_hasSignRatio (htw t _ _ _ _ (hcls c)) J (orb c), ← hu' c,
      Units.val_mul]
    congr 2
    have hz : F c z = 0 := hFw c _
    simp only [hFp, hz, sub_zero]
    obtain ⟨i, s⟩ := c
    cases s
    · simp
    · rw [Finset.prod_eq_single i (fun j _ hj => by simp [Ne.symm hj])
        fun hi => absurd (Finset.mem_univ i) hi]
      simp
  -- the counted orbits
  have honly : ∀ (y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (R.generator fun _ => true).1 y.1), IsHatClass D _ y φ →
      ∀ o ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (R.generator fun _ => true).1 y.1 φ,
        ∃ c : Fin D.d × Bool, ∃ e : (Y c.1).1 = y, e ▸ cls c = φ ∧ o = orb c := by
    intro y φ hφ o ho
    obtain ⟨c, rfl, hc⟩ := IsBandPair.exists_lens_of_mem_moduli A hJp hφ ho
    have hoc : o = orb c := mem_singleton_iff.1 ((horb c).le (mem_iUnion₂.2 ⟨φ, hc, ho⟩))
    exact ⟨c, rfl, eq_of_mem_unparametrizedModuli (hmem c) (hoc ▸ ho), hoc⟩
  ext y
  rw [hatSigned_single_apply, Finsupp.zero_apply, CoherentOrientation.signedCount]
  by_cases hy : ∃ i, Y i = y
  swap
  · refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
    split_ifs with hφ
    · refine finsum_mem_eq_zero_of_forall_eq_zero fun o ho => ?_
      obtain ⟨c, e, -⟩ := honly _ φ hφ o ho
      exact absurd ⟨c.1, Subtype.ext e⟩ hy
    · rfl
  obtain ⟨i, rfl⟩ := hy
  have hne : cls (i, true) ≠ cls (i, false) := fun e => by
    have h1 := (hcls (i, false) _ (hpo i) _).2 rfl
    rw [← e] at h1
    have h2 := (hcls (i, true) _ (hpo i) _).1 h1
    simp [hFp] at h2
  have hmod : ∀ s, unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (R.generator fun _ => true).1 (Y i).1.1 (cls (i, s)) =
        {orb (i, s)} := fun s => Subset.antisymm
    (fun o ho => (horb (i, s)).le (mem_iUnion₂.2 ⟨_, hcls (i, s), ho⟩))
    (singleton_subset_iff.2 (hmem (i, s)))
  rw [finsum_eq_sum_of_support_subset _ (s := {cls (i, true), cls (i, false)}) ?_,
    Finset.sum_pair hne]
  · erw [if_pos (hhat (i, true)), if_pos (hhat (i, false)), hmod true, hmod false,
      finsum_mem_singleton, finsum_mem_singleton, hratio (i, true), hratio (i, false), if_pos rfl,
      if_neg Bool.false_ne_true, one_mul]
    simp only [t, neg_mul, mul_right_comm _ (u (i, false)), Int.units_mul_self, one_mul,
      Units.val_neg, neg_add_cancel]
  · intro φ hφ
    simp only [Function.mem_support, ne_eq] at hφ
    obtain ⟨hP, hne'⟩ := ite_ne_right_iff.1 hφ
    obtain ⟨o, ho, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero hne'
    obtain ⟨⟨j, s⟩, e, hj, -⟩ := honly _ φ hP o ho
    obtain rfl : j = i := by
      by_contra hji
      have := congrFun (R.bijective_generator.injective e) j
      simp [update_of_ne hji] at this
    rw [← hj]
    cases s <;> simp

/-- **The top of two small waves is a cycle** of some system, chosen before the paths: at some
path in every generic set and every neighbourhood of the complex structure. -/
theorem exists_system_topCycle {G : Fin D.d → ℝ × ℝ → D.Surface}
    (hG : IsBandFamily (range D.w) G) {v v' : ℝ × ℝ} (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v')
    (hl : ∀ i, range (D.lower i) = range (bandCurve G v i))
    (hu : ∀ i, range (D.upper i) = range (bandCurve G v' i)) (A : AnalyticData D)
    (θ : ↥(univ : Set D.Generator))
    (hθ : θ.1.1 = SymmetricProductSpace.mk (topPoint G v v')) :
    ∃ o : Systems A, ∀ Good, A.HoldsForGenericPath Good →
      ∀ O ∈ 𝓝 (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)),
        ∃ J ∈ O, A.IsPath J ∧ Good J ∧ hatSigned o J (single θ 1) = 0 := by
  obtain ⟨G', hG', htop⟩ := exists_isBandPair_wave hG hv hv' hne hl hu
  exact hG'.exists_system_cycle A θ
    (hθ.trans (congrArg SymmetricProductSpace.mk (funext fun k => (htop k).symm)))

end FarFloer.Based.Isotopy

end
