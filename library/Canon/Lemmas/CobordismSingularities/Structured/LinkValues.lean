import Canon.Lemmas.CobordismSingularities.Structured.ProductStrata
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.Bordism.Higher.LocalEquation

/-!
# The values of the links of a datum, vector by vector

A link of a singularity datum, read through a frame, is a cylinder with a structure.  So at a
point of a stratum the vectors of the link with a radial component and a vector at the label form
a linear space that contains every radial component and every vector at the label, and a vector is
determined by its image in the bundle of the stratum.

## Main results

* `StratumBundle.exists_frame`: every label has an orthonormal frame.
* `StructuredSingularityDatum.mem_frameCylinder_iff`: the cylinder of a link through a frame.
* `StructuredSingularityDatum.eq_of_link_value_eq`: a vector is determined by its image.
* `StructuredSingularityDatum.exists_link_value`: every radial component and vector at the label
  occurs with every vector of a link.
-/

open Bundle HigherBord Filter

open scoped Topology

namespace CobordismSingularities

/-- Every point of the space of a bundle has an orthonormal frame. -/
theorem StratumBundle.exists_frame {r : ℕ} (B : StratumBundle r) (x : B.Base) :
    ∃ α : OrthonormalFrameB r B.Fiber, α.proj = x := by
  let e := (trivializationAt (EuclideanSpace ℝ (Fin r)) B.Fiber x).linearEquivAt ℝ x
    (mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin r)) B.Fiber x)
  have : FiniteDimensional ℝ (B.Fiber x) := e.symm.finiteDimensional
  have hr : Module.finrank ℝ (B.Fiber x) = r := by rw [e.finrank_eq, finrank_euclideanSpace_fin]
  exact ⟨⟨x, (stdOrthonormalBasis ℝ (B.Fiber x)).reindex (finCongr hr)⟩, rfl⟩

variable {n : ℕ}

/-- A time in the box of a link over every parameter is one over the point. -/
theorem mem_boxFamily_linkIntervals {k l : ℕ} {t : Fin n → ℝ} {s : ExtSimplex l}
    (ht : (t, s) ∈ boxFamily (StructuredSingularityDatum.linkIntervalsOver n k l))
    (s₀ : ExtSimplex 0) : (t, s₀) ∈ boxFamily (linkIntervals n k) := by
  obtain rfl : s₀ = ExtSimplex.map (fun _ => 0) s := Subtype.ext (funext fun c => by
    obtain rfl : c = 0 := Fin.fin_one_eq_zero c
    have hone : ∀ u : ExtSimplex 0, u.1 0 = 1 := fun u => by simpa [Fin.sum_univ_one] using u.2
    exact (hone _).trans (hone _).symm)
  exact ht

/-- There is a time at `1/2` in the looped directions in the box of a link. -/
theorem exists_mem_boxFamily_linkIntervals (n i : ℕ) :
    ∃ t : Fin n → ℝ, (∀ d : Fin n, (d : ℕ) < i → t d = 1 / 2) ∧
      ∀ s : ExtSimplex 0, (t, s) ∈ boxFamily (linkIntervals n i) := by
  obtain ⟨t, hh, ht⟩ := exists_time_linkIntervalsOver n i 0
  exact ⟨t, hh, fun s => mem_boxFamily_linkIntervals (ht s) s⟩

namespace StructuredSingularityDatum

variable {k : ℕ} (X : StructuredSingularityDatum n k) (i : Fin k) (j : Fin ((i : ℕ) + 1))
  (α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.bundle i.succ).Fiber)

/-- A point, a vector, a radial component and frame coordinates with a value lie in a link iff
they lie in its cylinder at one time of the box, hence at all. -/
theorem mem_frameCylinder_iff {t : Fin n → ℝ} {s : ExtSimplex 0}
    (ht : (t, s) ∈ boxFamily (linkIntervals n i)) (hh : ∀ d : Fin n, (d : ℕ) < i → t d = 1 / 2)
    (e : PointVector) (b : ℝ) (v : EuclideanSpace ℝ (Fin (n - ((i : ℕ) + 1))))
    (y : (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Total) :
    ((((e.1, (t, s)), (e.2, linkDirection n i b v)), y) :
        (X.toStructuredShape.truncate i i.isLt.le).Graph j 0) ∈
          X.toStructuredShape.frameCylinder i α j ↔
      ((e, (b, (⟨α.proj, α.basis.repr.symm v⟩ : (X.bundle i.succ).Total))), y) ∈ X.link i j := by
  refine ⟨fun ⟨_, _, b', v', hv, hl⟩ => ?_, fun hl => ⟨ht, hh, b, v, rfl, hl⟩⟩
  obtain ⟨rfl, rfl⟩ := linkDirection_inj (i.isLt.trans_le X.length_le) hv
  exact hl

/-- At a point of a link a vector, with its radial component and vector at the label, is
determined by its image in the bundle of the stratum. -/
theorem eq_of_link_value_eq {e e' : PointVector} {p p' : ℝ × (X.bundle i.succ).Total}
    {y : (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Total}
    (h : ((e, p), y) ∈ X.link i j) (h' : ((e', p'), y) ∈ X.link i j)
    (hpt : e.1 = e'.1) (hproj : p.2.proj = p'.2.proj) : e = e' ∧ p = p' := by
  obtain ⟨α, hα⟩ := (X.bundle i.succ).exists_frame p.2.proj
  obtain ⟨b, ⟨x, w⟩⟩ := p
  obtain ⟨b', ⟨x', w'⟩⟩ := p'
  obtain ⟨x₀, B⟩ := α
  obtain rfl : x₀ = x := hα
  obtain rfl : x₀ = x' := hproj
  obtain ⟨t, hh, ht⟩ := exists_mem_boxFamily_linkIntervals n i
  let s : ExtSimplex 0 := ⟨fun _ => 1, by simp⟩
  have hz := (X.mem_frameCylinder_iff i j ⟨x₀, B⟩ (ht s) hh e b (B.repr w) y).2
    ((congrArg (fun v => ((e, (b, (⟨x₀, v⟩ : (X.bundle i.succ).Total))), y) ∈ X.link i j)
      (LinearIsometryEquiv.symm_apply_apply B.repr w)).mpr h)
  have hz' :=
    (X.mem_frameCylinder_iff i j ⟨x₀, B⟩ (ht s) hh e' b' (B.repr w') y).2
      ((congrArg (fun v => ((e', (b', (⟨x₀, v⟩ : (X.bundle i.succ).Total))), y) ∈ X.link i j)
        (LinearIsometryEquiv.symm_apply_apply B.repr w')).mpr h')
  obtain ⟨r, σ, -, hσ⟩ := (X.isLink i ⟨x₀, B⟩).1 j
  obtain ⟨F, -, hlin, hG⟩ := (hσ 0).2.2
  rw [show X.toStructuredShape.frameCylinder i ⟨x₀, B⟩ j = _ from hG] at hz hz'
  obtain ⟨q, hq⟩ := hz
  obtain ⟨q', hq'⟩ := hz'
  have hx : q.1.1 = q'.1.1 := by
    have h1 : q.1.1.toInf = (e.1, (t, s)) := congrArg (fun z => z.1.1) hq
    have h2 : q'.1.1.toInf = (e'.1, (t, s)) := congrArg (fun z => z.1.1) hq'
    exact Prod.ext (extendZero_injective r ((congrArg Prod.fst h1).trans
        (hpt.trans (congrArg Prod.fst h2).symm)))
      ((congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm :)
  obtain ⟨a, L, hL⟩ := hlin q.1.1 q.2.1.1 q.2.2
  have he := hL q rfl
  rw [show F q = y from congrArg Prod.snd hq, ← show F q' = y from congrArg Prod.snd hq',
    hL q' hx.symm] at he
  have hv : q.1.2 = q'.1.2 := congrArg Subtype.val
    (L.injective (TotalSpace.mk_inj.1 he)).symm
  have h1 : extendZero r q.1.2.1 = e.2 := congrArg (fun z => z.1.2.1) hq
  have h2 : extendZero r q'.1.2.1 = e'.2 := congrArg (fun z => z.1.2.1) hq'
  have h3 : q.1.2.2 = linkDirection n i b (B.repr w) := congrArg (fun z => z.1.2.2) hq
  have h4 : q'.1.2.2 = linkDirection n i b' (B.repr w') := congrArg (fun z => z.1.2.2) hq'
  obtain ⟨rfl, hw⟩ := linkDirection_inj (i.isLt.trans_le X.length_le)
    (h3.symm.trans ((congrArg Prod.snd hv).trans h4))
  refine ⟨Prod.ext hpt ?_, ?_⟩
  · rw [← h1, ← h2, hv]
  · rw [B.repr.injective hw]

/-- With a vector of a link every radial component and every vector at its label occurs. -/
theorem exists_link_value {e : PointVector} {p : ℝ × (X.bundle i.succ).Total}
    {y : (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Total} (h : ((e, p), y) ∈ X.link i j)
    (b' : ℝ) (w' : (X.bundle i.succ).Fiber p.2.proj) :
    ∃ y', ((e, (b', (⟨p.2.proj, w'⟩ : (X.bundle i.succ).Total))), y') ∈ X.link i j := by
  obtain ⟨α, hα⟩ := (X.bundle i.succ).exists_frame p.2.proj
  obtain ⟨b, ⟨x, w⟩⟩ := p
  obtain ⟨x₀, B⟩ := α
  obtain rfl : x₀ = x := hα
  obtain ⟨t, hh, ht⟩ := exists_mem_boxFamily_linkIntervals n i
  let s : ExtSimplex 0 := ⟨fun _ => 1, by simp⟩
  have hz := (X.mem_frameCylinder_iff i j ⟨x₀, B⟩ (ht s) hh e b (B.repr w) y).2
    ((congrArg (fun v => ((e, (b, (⟨x₀, v⟩ : (X.bundle i.succ).Total))), y) ∈ X.link i j)
      (LinearIsometryEquiv.symm_apply_apply B.repr w)).mpr h)
  obtain ⟨r, σ, -, hσ⟩ := (X.isLink i ⟨x₀, B⟩).1 j
  obtain ⟨F, -, hlin, hG⟩ := (hσ 0).2.2
  rw [show X.toStructuredShape.frameCylinder i ⟨x₀, B⟩ j = _ from hG] at hz
  obtain ⟨q, hq⟩ := hz
  -- the direction `d ≥ i` is tangent: the cylinder is invariant under moves in it
  have htan : ∀ d : Fin n, (i : ℕ) ≤ d →
      ((0, Pi.single d 1) : (Fin r → ℝ) × (Fin n → ℝ)) ∈ verticalSpace (σ 0).M q.1.1 := by
    intro d hd
    show _ ∈ tangentSpace (Total.toAmbient '' (σ 0).M) q.1.1.toAmbient
    refine mem_tangentSpace_iff.2 fun c G hG' => ?_
    let γ : ℝ → Ambient r n 0 := fun τ => (q.1.1.1, (q.1.1.2.1 + τ • Pi.single d 1, q.1.1.2.2.1))
    have hγ : HasDerivAt γ (0, (Pi.single d 1, 0)) 0 := by
      refine (hasDerivAt_const _ _).prodMk (HasDerivAt.prodMk ?_ (hasDerivAt_const _ _))
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single d (1 : ℝ))).const_add q.1.1.2.1
    refine hG'.fderiv_velocity_eq_zero hγ (by simp [γ, Total.toAmbient]) ?_
    have hopen : ∀ᶠ τ in 𝓝 (0 : ℝ),
        (t + τ • Pi.single d 1, s) ∈ boxFamily (linkIntervals n i) := by
      refine eventually_all.2 fun c' => ?_
      have hc : Tendsto (fun τ : ℝ => (t + τ • Pi.single d (1 : ℝ) : Fin n → ℝ) c') (𝓝 0)
          (𝓝 (t c')) := by
        have h0 : Continuous fun τ : ℝ => (t + τ • Pi.single d (1 : ℝ) : Fin n → ℝ) c' := by
          fun_prop
        simpa using h0.tendsto 0
      exact (hc.eventually (lt_mem_nhds (ht s c').1)).and (hc.eventually (gt_mem_nhds (ht s c').2))
    filter_upwards [hopen] with τ hτ
    have hh' : ∀ c' : Fin n, (c' : ℕ) < i → (t + τ • Pi.single d (1 : ℝ) : Fin n → ℝ) c' = 1 / 2 :=
      fun c' hc' => by
        have hne : c' ≠ d := fun h0 => absurd (h0 ▸ hd) (not_le.2 hc')
        simp [hne, hh c' hc']
    have hz' := (X.mem_frameCylinder_iff i j ⟨x₀, B⟩ hτ hh' e b (B.repr w) y).2
      ((congrArg (fun v => ((e, (b, (⟨x₀, v⟩ : (X.bundle i.succ).Total))), y) ∈ X.link i j)
        (LinearIsometryEquiv.symm_apply_apply B.repr w)).mpr h)
    rw [show X.toStructuredShape.frameCylinder i ⟨x₀, B⟩ j = _ from hG] at hz'
    obtain ⟨q', hq'⟩ := hz'
    have h1 : q'.1.1.toInf = (e.1, (t + τ • Pi.single d 1, s)) := congrArg (fun z => z.1.1) hq'
    have h2 : q.1.1.toInf = (e.1, (t, s)) := congrArg (fun z => z.1.1) hq
    refine ⟨q'.1.1, q'.2.1.1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · exact extendZero_injective r ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
    · show q'.1.1.2.1 = q.1.1.2.1 + τ • Pi.single d 1
      rw [show q'.1.1.2.1 = t + τ • Pi.single d 1 from congrArg (fun z => z.2.1) h1,
        show q.1.1.2.1 = t from congrArg (fun z => z.2.1) h2]
    · show q'.1.1.2.2.1 = q.1.1.2.2.1
      rw [show q'.1.1.2.2 = s from congrArg (fun z => z.2.2) h1,
        show q.1.1.2.2 = s from congrArg (fun z => z.2.2) h2]
  set u : Fin n → ℝ := linkDirection n i b' (B.repr w') - q.1.2.2
  have hu : ((0, u) : (Fin r → ℝ) × (Fin n → ℝ)) ∈ verticalSpace (σ 0).M q.1.1 := by
    have he : ((0, u) : (Fin r → ℝ) × (Fin n → ℝ)) =
        ∑ d, u d • ((0, Pi.single d 1) : (Fin r → ℝ) × (Fin n → ℝ)) := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, ← Pi.single_smul, Finset.univ_sum_single]
    rw [he]
    refine Submodule.sum_mem _ fun d _ => ?_
    by_cases hd : (i : ℕ) ≤ d
    · exact Submodule.smul_mem _ _ (htan d hd)
    · have h3 : q.1.2.2 = linkDirection n i b (B.repr w) := congrArg (fun z => z.1.2.2) hq
      have h0 : u d = 0 := by
        simp only [u, h3, Pi.sub_apply, linkDirection]
        rw [dif_neg (by omega), if_neg (by omega), dif_neg (by omega), if_neg (by omega), sub_zero]
      rw [h0, zero_smul]
      exact Submodule.zero_mem _
  let q₁ : cornerBundle (σ 0).M (i - (j : ℕ)) :=
    ⟨(q.1.1, q.1.2 + (0, u)), ⟨⟨q.2.1.1, Submodule.add_mem _ q.2.1.2 hu⟩, q.2.2⟩⟩
  have hmem : ((((e.1, (t, s)), (e.2, linkDirection n i b' (B.repr w'))), F q₁) :
      (X.toStructuredShape.truncate i i.isLt.le).Graph j 0) ∈
        X.toStructuredShape.frameCylinder i ⟨x₀, B⟩ j := by
    rw [show X.toStructuredShape.frameCylinder i ⟨x₀, B⟩ j = _ from hG]
    refine ⟨q₁, Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) rfl⟩
    · exact congrArg (fun z => z.1.1) hq
    · show extendZero r (q.1.2.1 + 0) = e.2
      rw [add_zero]
      exact congrArg (fun z => z.1.2.1) hq
    · show q.1.2.2 + u = _
      exact add_sub_cancel _ _
  exact ⟨F q₁, (congrArg
    (fun v => ((e, (b', (⟨x₀, v⟩ : (X.bundle i.succ).Total))), F q₁) ∈ X.link i j)
    (LinearIsometryEquiv.symm_apply_apply B.repr w')).mp
      ((X.mem_frameCylinder_iff i j ⟨x₀, B⟩ (ht s) hh e b' (B.repr w') _).1 hmem)⟩

end StructuredSingularityDatum

end CobordismSingularities
