import Canon.CobordismSingularities.Structured.Stratum
import Canon.Lemmas.Bordism.Higher.StrHomeomorph

/-!
# The vectors and values of a stratum with structure

A stratum lies in finitely many coordinates, its vectors at a point form a subspace on which the
value is linear in one fibre, its points are compact over compact sets of times and its vectors
are closed over the box, with a continuous value.

## Main results

* `CobordismSingularities.Extend.eq_of_fst_eq`: the value is a function of the vector.
* `CobordismSingularities.Extend.exists_smul_add`: linearity.
* `CobordismSingularities.Extend.isCompact_points`: compactness over compact sets of times.
* `CobordismSingularities.Extend.mem_image_fst_of_mem_closure`: the vectors are closed.
* `CobordismSingularities.Extend.exists_continuousOn_value`: the value is continuous.
-/

open Bundle Filter HigherBord Topology

noncomputable section

namespace CobordismSingularities.Extend

variable {n j c l m r : ℕ} {K : Fin n → ℕ} {B : Type} {E : B → Type}
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]
  {I : ∀ d : Fin n, IntSimplex (K d) l}
  {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}

/-- A point and vector in finitely many coordinates as ones of `ℝ^∞`. -/
def vecToInf (r : ℕ) (q : Total r n l × ((Fin r → ℝ) × (Fin n → ℝ))) :
    TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ)) :=
  (q.1.toInf, (extendZero r q.2.1, q.2.2))

/-- The first coordinates of a point and vector of `ℝ^∞`. -/
def vecRestrict (r : ℕ) (y : TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ))) :
    Total r n l × ((Fin r → ℝ) × (Fin n → ℝ)) :=
  ((fun i => y.1.1 i, y.1.2), (fun i => y.2.1 i, y.2.2))

/-- Restricting undoes extending. -/
theorem vecRestrict_vecToInf (q : Total r n l × ((Fin r → ℝ) × (Fin n → ℝ))) :
    vecRestrict r (vecToInf r q) = q :=
  Prod.ext (Prod.ext (funext fun i => dif_pos i.2) rfl)
    (Prod.ext (funext fun i => dif_pos i.2) rfl)

/-- A point and vector which vanish from the coordinate `r` on are extended from their first
coordinates. -/
theorem vecToInf_vecRestrict {y : TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ))}
    (h : ∀ p, r ≤ p → y.1.1 p = 0 ∧ y.2.1 p = 0) : vecToInf r (vecRestrict r y) = y := by
  refine Prod.ext (Prod.ext (funext fun p => ?_) rfl) (Prod.ext (funext fun p => ?_) rfl) <;>
  · by_cases hp : p < r
    · exact dif_pos hp
    · simp [vecToInf, Total.toInf, extendZero, hp, h p (not_lt.1 hp)]

/-- Restricting is continuous. -/
theorem continuous_vecRestrict : Continuous (vecRestrict (n := n) (l := l) r) :=
  ((continuous_pi fun _ => (continuous_apply _).comp (continuous_fst.comp continuous_fst)).prodMk
    (continuous_snd.comp continuous_fst)).prodMk
    ((continuous_pi fun _ => (continuous_apply _).comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))

/-- The coordinates of an extended point and vector. -/
theorem vecToInf_eq_zero (q : Total r n l × ((Fin r → ℝ) × (Fin n → ℝ))) {p : ℕ} (hp : r ≤ p) :
    (vecToInf r q).1.1 p = 0 ∧ (vecToInf r q).2.1 p = 0 :=
  ⟨dif_neg (not_lt.2 hp), dif_neg (not_lt.2 hp)⟩

/-- A stratum lies in finitely many coordinates. -/
theorem exists_bound (h : IsBundleStratum c I G) :
    ∃ r, ∀ β, ∀ z ∈ G β, ∀ p, r ≤ p → z.1.1.1 p = 0 ∧ z.1.2.1 p = 0 := by
  obtain ⟨r, σ, -, hσ⟩ := h
  refine ⟨r, fun β z hz p hp => ?_⟩
  obtain ⟨-, -, F, -, -, hG⟩ := hσ β
  rw [hG] at hz
  obtain ⟨q, rfl⟩ := hz
  exact vecToInf_eq_zero q.1 hp

/-- The value is a function of the point and the vector. -/
theorem eq_of_fst_eq (h : IsBundleStratum c I G) (β : Fin m)
    {z z' : GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l} (hz : z ∈ G β) (hz' : z' ∈ G β)
    (he : z.1 = z'.1) : z = z' := by
  obtain ⟨r, σ, -, hσ⟩ := h
  obtain ⟨-, -, F, -, -, hG⟩ := hσ β
  rw [hG] at hz hz'
  obtain ⟨q, rfl⟩ := hz
  obtain ⟨q', rfl⟩ := hz'
  have : q.1 = q'.1 :=
    (vecRestrict_vecToInf q.1).symm.trans
      ((congrArg (vecRestrict r) he).trans (vecRestrict_vecToInf q'.1))
  rw [Subtype.ext this]

/-- The vectors at a point form a subspace, on which the value is linear in one fibre. -/
theorem exists_smul_add (h : IsBundleStratum c I G) (β : Fin m)
    {z z' : GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l} (hz : z ∈ G β) (hz' : z' ∈ G β)
    (he : z.1.1 = z'.1.1) (a a' : ℝ) :
    ∃ (b : B) (v v' : E b), z.2 = ⟨b, v⟩ ∧ z'.2 = ⟨b, v'⟩ ∧
      ((z.1.1, a • z.1.2 + a' • z'.1.2), TotalSpace.mk b (a • v + a' • v')) ∈ G β := by
  obtain ⟨r, σ, -, hσ⟩ := h
  obtain ⟨-, -, F, -, hlin, hG⟩ := hσ β
  rw [hG] at hz hz' ⊢
  obtain ⟨q, rfl⟩ := hz
  obtain ⟨q', rfl⟩ := hz'
  have hx : q.1.1 = q'.1.1 := Total.toInf_injective he
  obtain ⟨b, e, hb⟩ := hlin q.1.1 q.2.1.1 q.2.2
  have hu' : q'.1.2 ∈ verticalSpace (σ β).M q.1.1 := hx ▸ q'.2.1.2
  let q'' : cornerBundle (σ β).M c :=
    ⟨(q.1.1, a • q.1.2 + a' • q'.1.2),
      ⟨q.2.1.1, Submodule.add_mem _ (Submodule.smul_mem _ _ q.2.1.2)
        (Submodule.smul_mem _ _ hu')⟩, q.2.2⟩
  refine ⟨b, _, _, hb q rfl, hb q' hx.symm, q'', Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) ?_⟩
  · funext p
    by_cases hp : p < r <;> simp [q'', extendZero, hp]
  · refine (hb q'' rfl).trans ?_
    congr 1
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg e (Subtype.ext rfl)

/-- The values at one point lie in one fibre. -/
theorem proj_eq (h : IsBundleStratum c I G) (β : Fin m)
    {z z' : GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l} (hz : z ∈ G β) (hz' : z' ∈ G β)
    (he : z.1.1 = z'.1.1) : z.2.proj = z'.2.proj := by
  obtain ⟨b, v, v', e, e', -⟩ := exists_smul_add h β hz hz' he 0 0
  rw [e, e']

/-- The zero vector at a point of a stratum. -/
theorem exists_zero_vector (h : IsBundleStratum c I G) (β : Fin m)
    {z : GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l} (hz : z ∈ G β) :
    ((z.1.1, 0), TotalSpace.mk z.2.proj 0) ∈ G β := by
  obtain ⟨b, v, v', e, -, hz0⟩ := exists_smul_add h β hz hz rfl 0 0
  rw [show z.2.proj = b by rw [e]]
  simpa using hz0

/-- The points of a stratum over a compact set of times and parameters of its box form a compact
set. -/
theorem isCompact_points (h : IsBundleStratum c I G) (β : Fin m)
    {T : Set ((Fin n → ℝ) × ExtSimplex l)} (hT : T ⊆ boxFamily I) (hTc : IsCompact T) :
    IsCompact ((fun z => z.1.1) '' G β ∩ Prod.snd ⁻¹' T) := by
  obtain ⟨r, σ, -, hσ⟩ := h
  obtain ⟨hI, -, F, -, -, hG⟩ := hσ β
  let S : Set (Total r n l) := {x | ∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p}
  have hS : IsClosed S := by
    simp only [S, Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((continuous_apply p).comp continuous_fst)
  have hK : IsCompact ((σ β).M ∩ Prod.snd ⁻¹' T ∩ S) :=
    ((σ β).proper T (hI ▸ hT) hTc).inter_right hS
  have hcont : Continuous (Total.toInf : Total r n l → TotalInf n l) := by
    refine Continuous.prodMk (continuous_pi fun q => ?_) continuous_snd
    unfold extendZero
    split
    · exact (continuous_apply _).comp continuous_fst
    · exact continuous_const
  convert hK.image hcont using 1
  rw [hG]
  ext y
  constructor
  · rintro ⟨⟨_, ⟨q, rfl⟩, rfl⟩, hy⟩
    exact ⟨q.1.1, ⟨⟨q.2.1.1, hy⟩, q.2.2⟩, rfl⟩
  · rintro ⟨x, ⟨⟨hx, hxT⟩, hxS⟩, rfl⟩
    exact ⟨⟨_, ⟨⟨(x, 0), ⟨hx, Submodule.zero_mem _⟩, hxS⟩, rfl⟩, rfl⟩, hxT⟩

/-- The vectors of a stratum are closed over its box. -/
theorem mem_image_fst_of_mem_closure (h : IsBundleStratum c I G) (β : Fin m)
    {y : TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ))} (hy : y ∈ closure (Prod.fst '' G β))
    (hb : y.1.2 ∈ boxFamily I) : y ∈ Prod.fst '' G β := by
  obtain ⟨r, σ, -, hσ⟩ := h
  obtain ⟨hI, -, F, -, -, hG⟩ := hσ β
  have himg : Prod.fst '' G β = vecToInf r '' cornerBundle (σ β).M c := by
    rw [hG, ← Set.range_comp, Set.image_eq_range]
    rfl
  rw [himg] at hy ⊢
  have hzero : ∀ p, r ≤ p → y.1.1 p = 0 ∧ y.2.1 p = 0 := fun p hp => by
    have h1 : IsClosed {y : TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ)) | y.1.1 p = 0} :=
      isClosed_eq ((continuous_apply p).comp (continuous_fst.comp continuous_fst)) continuous_const
    have h2 : IsClosed {y : TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ)) | y.2.1 p = 0} :=
      isClosed_eq ((continuous_apply p).comp (continuous_fst.comp continuous_snd)) continuous_const
    refine closure_minimal ?_ (h1.inter h2) hy
    rintro _ ⟨q, -, rfl⟩
    exact vecToInf_eq_zero q hp
  have hq : vecRestrict r y ∈ closure (cornerBundle (σ β).M c) :=
    map_mem_closure continuous_vecRestrict hy (by
      rintro _ ⟨q, hq, rfl⟩
      rwa [vecRestrict_vecToInf])
  refine ⟨_, ⟨⟨?_, ?_⟩, fun p hp => ?_⟩, vecToInf_vecRestrict hzero⟩
  · exact (σ β).isClosed _
      (map_mem_closure continuous_fst hq fun q hq' => hq'.1.1) (hI.symm ▸ hb)
  · have : (𝓝[cornerBundle (σ β).M c] vecRestrict r y).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 hq
    refine (σ β).mem_verticalSpace_of_tendsto
      ((σ β).isClosed _ (map_mem_closure continuous_fst hq fun q hq' => hq'.1.1) (hI.symm ▸ hb))
      (f := 𝓝[cornerBundle (σ β).M c] vecRestrict r y) (y := Prod.fst) (v := Prod.snd)
      (continuousWithinAt_fst.tendsto) ?_ ?_ (continuousWithinAt_snd.tendsto)
    · exact eventually_nhdsWithin_of_forall fun q hq' => hq'.1.1
    · exact eventually_nhdsWithin_of_forall fun q hq' => hq'.1.2
  · exact closure_minimal (fun q hq' => hq'.2 p hp)
      (isClosed_le continuous_const
        ((continuous_apply p).comp (continuous_fst.comp continuous_fst))) hq

/-- The value is continuous on the vectors of a stratum. -/
theorem exists_continuousOn_value (h : IsBundleStratum c I G) (β : Fin m) [Nonempty B] :
    ∃ V : TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ)) → TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E,
      ContinuousOn V (Prod.fst '' G β) ∧ ∀ z ∈ G β, V z.1 = z.2 := by
  classical
  obtain ⟨r, σ, -, hσ⟩ := h
  obtain ⟨hI, -, F, hF, -, hG⟩ := hσ β
  let V : TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ)) → TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E :=
    fun y => if hy : vecRestrict r y ∈ cornerBundle (σ β).M c then F ⟨_, hy⟩
      else TotalSpace.mk (Classical.arbitrary B) 0
  have hmem : ∀ y ∈ Prod.fst '' G β, vecRestrict r y ∈ cornerBundle (σ β).M c := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hG] at hz
    obtain ⟨q, rfl⟩ := hz
    exact (vecRestrict_vecToInf q.1).symm ▸ q.2
  refine ⟨V, ?_, fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have he : (Prod.fst '' G β).domRestrict V = fun y => F ⟨_, hmem y.1 y.2⟩ :=
      funext fun y => dif_pos (hmem y.1 y.2)
    rw [he]
    exact hF.comp ((continuous_vecRestrict.comp continuous_subtype_val).subtype_mk _)
  · rw [hG] at hz
    obtain ⟨q, rfl⟩ := hz
    show V (vecToInf r q.1) = F q
    have hq : vecRestrict r (vecToInf r q.1) ∈ cornerBundle (σ β).M c :=
      (vecRestrict_vecToInf q.1).symm ▸ q.2
    exact (dif_pos hq).trans (congrArg F (Subtype.ext (vecRestrict_vecToInf q.1)))

end CobordismSingularities.Extend
