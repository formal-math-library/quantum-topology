/-
The families over the triangle exist and form a Baire space.
-/
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming
import Canon.Lemmas.FloerAnalysis.TRI.FamilySpace
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFamilies

/-!
# The space of nearly symmetric families over the triangle

Off the ends, where a family is prescribed, only a compact part of the triangle is left, so
taming is open among the smooth families of almost complex structures with the prescribed values.
Hence the families over the triangle of each corner size form a Baire space, and they exist.

## Main results

* `FloerAnalysis.eventually_isTriangleFamily`: taming is open.
* `FloerAnalysis.baireSpace_isTriangleFamily`: the Baire property.
* `FloerAnalysis.exists_isTriangleFamily`: existence for every corner size.
* `FloerAnalysis.holdsForGenericTriangleFamily_of_forall_dense`: countably many open dense sets
  give a generic property.
* `FloerAnalysis.holdsForGenericTriangleFamily_forall`: countably many generic properties hold
  at once.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer HeegaardFloer.PathCoefficients

namespace FloerAnalysis

namespace FamilySpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The coefficients depend continuously on the smooth family and the point. -/
theorem continuousOn_familyCoefficients [FiniteDimensional ℝ E] {Q : Set (Family E X)}
    (hQ : ∀ J ∈ Q, ∀ x, ContDiffOn ℝ ∞ (familyCoefficients J x) (familyDomain E x)) (x₀ : X) :
    ContinuousOn (fun a : Q × (ℂ × E) => familyCoefficients a.1.1 x₀ a.2)
      (univ ×ˢ familyDomain E x₀) := by
  rintro ⟨J₀, q₀⟩ ⟨-, hq⟩
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨ρ, hρ, hρT⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target x₀).mem_nhds hq.2)
  obtain ⟨n, hn⟩ := exists_triangleCore_mem_nhdsWithin hq.1
  set L : Set (ℂ × E) := triangleCore n ×ˢ Metric.closedBall q₀.2 ρ with hL
  have hLs : L ⊆ familyDomain E x₀ := prod_mono (triangleCore_subset n) hρT
  have hu := tendsto_nhds_iff.1 (continuous_subtype_val.continuousAt (x := J₀)) x₀ 0 L
    ((isCompact_triangleCore n).prod (isCompact_closedBall _ _)) hLs
  have hd : (fun a : Q × (ℂ × E) => familyCoefficients a.1.1 x₀ a.2) =
      fun a => familyDeriv a.1.1 x₀ 0 a.2 0 :=
    funext fun a => (iteratedFDerivWithin_zero_apply 0).symm
  rw [hd]
  suffices h : ContinuousWithinAt (fun a : Q × (ℂ × E) => familyDeriv a.1.1 x₀ 0 a.2)
      (univ ×ˢ familyDomain E x₀) (J₀, q₀) from
    (continuous_eval_const (F := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => ℂ × E)
      (E →L[ℝ] E)) 0).continuousAt.comp_continuousWithinAt h
  have h0 : Tendsto (fun a : Q × (ℂ × E) => familyDeriv J₀.1 x₀ 0 a.2)
      (𝓝[univ ×ˢ familyDomain E x₀] (J₀, q₀)) (𝓝 (familyDeriv J₀.1 x₀ 0 q₀)) :=
    ((hQ _ J₀.2 x₀).continuousOn_iteratedFDerivWithin (by simp)
      (uniqueDiffOn_puncturedTriangle.prod (isOpen_extChartAt_target x₀).uniqueDiffOn)
      q₀ hq).tendsto.comp
      (continuous_snd.continuousWithinAt.tendsto_nhdsWithin fun a ha => ha.2)
  refine (Metric.tendsto_nhds (α := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => ℂ × E)
    (E →L[ℝ] E))).2 fun ε hε => ?_
  have hball : ∀ᶠ a : Q × (ℂ × E) in 𝓝[univ ×ˢ familyDomain E x₀] (J₀, q₀), a.2 ∈ L := by
    have hpre : L ∈ 𝓝[familyDomain E x₀] q₀ := by
      rw [hL, nhdsWithin_prod_eq]
      exact prod_mem_prod hn (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds q₀.2 hρ))
    exact (continuous_snd.continuousWithinAt.tendsto_nhdsWithin fun a ha => ha.2).eventually hpre
  filter_upwards [hball, (continuous_fst.continuousWithinAt (x := (J₀, q₀))).eventually
    ((tendstoUniformlyOn_familyDeriv_iff.1 hu) (ε / 2) (half_pos hε)),
    (Metric.tendsto_nhds (α := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => ℂ × E)
      (E →L[ℝ] E))).1 h0 (ε / 2) (half_pos hε)] with a ha h1 h2
  refine (dist_triangle _ (familyDeriv J₀.1 x₀ 0 a.2) _).trans_lt ?_
  exact (add_lt_add ((dist_comm _ _).trans_lt (h1 a.2 ha)) h2).trans_le (add_halves ε).le

/-- Smooth families act on tangent vectors continuously in the family, the point of the triangle
and the vector. -/
theorem continuous_action [FiniteDimensional ℝ E] {Q : Set (Family E X)}
    (hQ : ∀ J ∈ Q, ∀ x, ContDiffOn ℝ ∞ (familyCoefficients J x) (familyDomain E x)) :
    Continuous fun a : (Q × puncturedTriangle) × TangentBundle 𝓘(ℝ, E) X =>
      (⟨a.2.1, a.1.1.1 a.1.2 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  refine continuous_iff_continuousAt.2 fun a₀ => ?_
  set x₀ := a₀.2.1 with hx₀
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) x₀ with he
  rw [FiberBundle.continuousAt_totalSpace]
  have hproj : Continuous fun a : (Q × puncturedTriangle) × TangentBundle 𝓘(ℝ, E) X => a.2.1 :=
    (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E))).comp continuous_snd
  refine ⟨hproj.continuousAt, ?_⟩
  have hO : {a : (Q × puncturedTriangle) × TangentBundle 𝓘(ℝ, E) X |
      a.2.1 ∈ (chartAt E x₀).source} ∈ 𝓝 a₀ :=
    ((chartAt E x₀).open_source.preimage hproj).mem_nhds (mem_chart_source E x₀)
  have hv : ContinuousAt
      (fun a : (Q × puncturedTriangle) × TangentBundle 𝓘(ℝ, E) X => (e a.2).2) a₀ :=
    ((e.toOpenPartialHomeomorph.continuousAt (e.mem_source.2 (mem_chart_source E x₀))).comp_of_eq
      continuous_snd.continuousAt rfl).snd
  have hext : ContinuousAt (extChartAt 𝓘(ℝ, E) x₀) a₀.2.1 := continuousAt_extChartAt x₀
  have hc : ContinuousAt (fun a : (Q × puncturedTriangle) × TangentBundle 𝓘(ℝ, E) X =>
      familyCoefficients a.1.1.1 x₀ ((a.1.2 : ℂ), extChartAt 𝓘(ℝ, E) x₀ a.2.1)) a₀ := by
    refine PathSpace.continuousAt_comp_of_continuousOn
      (f := fun b : Q × (ℂ × E) => familyCoefficients b.1.1 x₀ b.2)
      (a := fun a : (Q × puncturedTriangle) × TangentBundle 𝓘(ℝ, E) X => a.1.1)
      (continuousOn_familyCoefficients hQ x₀) continuous_fst.fst.continuousAt
      ((continuous_subtype_val.comp continuous_fst.snd).continuousAt.prodMk
        (hext.comp_of_eq hproj.continuousAt rfl)) ?_
    filter_upwards [hO] with a ha
    exact ⟨a.1.2.2, (extChartAt 𝓘(ℝ, E) x₀).map_source (by rwa [extChartAt_source])⟩
  refine (hc.clm_apply hv).congr ?_
  filter_upwards [hO] with a ha
  exact PathSpace.trivializationAt_action (fun _ => a.1.1.1 a.1.2) 0 ha a.2.2

end FamilySpace

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {T : ℝ}

variable (V Jab Jbc Jac T) in
/-- The admitted values of a family over the triangle: square `-1`, `i` on `V`, and the paths
on the ends. -/
def triangleValues : ℂ → SymmetricProductSpace S d →
    Set ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := fun z x =>
  structureValues V 0 x ∩ {L | (z ∈ incomingEnd T → L = Jab (stripCoordinate z) x) ∧
    (Complex.I * z ∈ incomingEnd T → L = Jbc (stripCoordinate (Complex.I * z)) x) ∧
    (z ∈ outgoingEnd T → L = Jac (stripCoordinate z) x)}

/-- The admitted values form closed sets. -/
theorem isClosed_triangleValues (z : ℂ) (x : SymmetricProductSpace S d) :
    IsClosed (triangleValues V Jab Jbc Jac T z x) := by
  have h : ∀ (p : Prop) (L₀ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), IsClosed {L | p → L = L₀} := by
    intro p L₀
    by_cases hp : p
    · simp [hp]
    · simp [hp]
  exact (isClosed_structureValues 0 x).inter ((h _ _).inter ((h _ _).inter (h _ _)))

/-- The incoming end is open. -/
theorem isOpen_incomingEnd (T : ℝ) : IsOpen (incomingEnd T) :=
  isOpen_lt (by fun_prop) (by fun_prop)

/-- The outgoing end is open. -/
theorem isOpen_outgoingEnd (T : ℝ) : IsOpen (outgoingEnd T) :=
  isOpen_lt (by fun_prop) (by fun_prop)

/-- The disc without the three ends, a compact subset of the punctured triangle. -/
theorem isCompact_sdiff_ends (T : ℝ) :
    IsCompact (Metric.closedBall (0 : ℂ) 1 \
      (incomingEnd T ∪ (Complex.I * ·) ⁻¹' incomingEnd T ∪ outgoingEnd T)) :=
  (isCompact_closedBall _ _).diff (((isOpen_incomingEnd T).union
    ((isOpen_incomingEnd T).preimage (by fun_prop))).union (isOpen_outgoingEnd T))

/-- The disc without the three ends avoids the vertices. -/
theorem sdiff_ends_subset (T : ℝ) :
    Metric.closedBall (0 : ℂ) 1 \
      (incomingEnd T ∪ (Complex.I * ·) ⁻¹' incomingEnd T ∪ outgoingEnd T) ⊆ puncturedTriangle := by
  have h1 : -Complex.I ∈ incomingEnd T := by
    show _ * ‖_‖ < ‖_‖
    norm_num [mul_neg, Complex.I_mul_I]
  have h3 : Complex.I ∈ outgoingEnd T := by
    show _ * ‖_‖ < ‖_‖
    norm_num [Complex.I_mul_I]
  refine fun z hz => ⟨hz.1, fun hv => hz.2 ?_⟩
  rcases hv with rfl | rfl | rfl
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr (by simpa using h1))
  · exact Or.inr h3

/-- The families over the triangle are the smooth families with admitted values all of whose
structures are nearly symmetric. -/
theorem isTriangleFamily_iff
    (hdab : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g)
    (hdbc : IsNearlySymmetric.Data SymmetricProductSpace.mk b c B V g)
    {J : FamilySpace.Family (Fin d → ℂ) (SymmetricProductSpace S d)} :
    IsTriangleFamily a b c B V g Jab Jbc Jac T J ↔
      J ∈ FamilySpace.smoothFamilies (Fin d → ℂ) (triangleValues V Jab Jbc Jac T) ∧
        ∀ z ∈ puncturedTriangle,
          IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => J z := by
  constructor
  · rintro ⟨hs, hn, he1, he2, he3⟩
    refine ⟨⟨contDiffOn_coefficients_family hs, fun z hz x => ⟨fun v => ⟨?_, fun hx => ?_⟩, ?_⟩⟩,
      fun z hz => (hn z hz).1.2⟩
    · exact (hn z hz).1.2.1.1 0 (by simp) x v
    · exact (hn z hz).1.2.2.1 0 (by simp) x hx v
    · exact ⟨fun h => congrFun (he1 z hz h) x, fun h => congrFun (he2 z hz h) x,
        fun h => congrFun (he3 z hz h) x⟩
  · rintro ⟨⟨hc, hv⟩, hn⟩
    refine ⟨Scaling.contMDiffOn_of_coefficients_param hc,
      fun z hz => ⟨⟨hdab, hn z hz⟩, hdbc, hn z hz⟩, fun z hz h => ?_, fun z hz h => ?_,
      fun z hz h => ?_⟩
    · exact funext fun x => (hv z hz x).2.1 h
    · exact funext fun x => (hv z hz x).2.2.1 h
    · exact funext fun x => (hv z hz x).2.2.2 h

/-- **Taming is open.**  Near a family over the triangle every smooth family with admitted values
is one. -/
theorem eventually_isTriangleFamily [CompactSpace S]
    (hdab : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g)
    (hdbc : IsNearlySymmetric.Data SymmetricProductSpace.mk b c B V g)
    {J₀ : FamilySpace.Family (Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ₀ : IsTriangleFamily a b c B V g Jab Jbc Jac T J₀) :
    Filter.Eventually (fun J : FamilySpace.Family (Fin d → ℂ) (SymmetricProductSpace S d) =>
        IsTriangleFamily a b c B V g Jab Jbc Jac T J)
      (𝓝[FamilySpace.smoothFamilies (Fin d → ℂ) (triangleValues V Jab Jbc Jac T)] J₀) := by
  obtain ⟨hJ₀Q, hn₀⟩ := (isTriangleFamily_iff hdab hdbc).1 hJ₀
  set Q := FamilySpace.smoothFamilies (Fin d → ℂ) (triangleValues V Jab Jbc Jac T) with hQ
  rw [nhdsWithin_eq_map_subtype_coe hJ₀Q]
  set q : Q := ⟨J₀, hJ₀Q⟩
  set C : Set ℂ := Metric.closedBall (0 : ℂ) 1 \
    (incomingEnd T ∪ (Complex.I * ·) ⁻¹' incomingEnd T ∪ outgoingEnd T) with hC
  have hV : IsOpen V := hdab.2.2.1
  have hCc : IsCompact (Subtype.val ⁻¹' C : Set puncturedTriangle) :=
    Topology.IsEmbedding.subtypeVal.isCompact_preimage' (isCompact_sdiff_ends T)
      (by rw [Subtype.range_coe]; exact sdiff_ends_subset T)
  have hK := hCc.prod
    (hV.preimage SymmetricProductSpace.mk.continuous).isClosed_compl.isCompact
  have hinj : ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V → Injective p := fun p hp =>
    not_not.1 fun h => hp (hdab.2.2.2.1 ⟨p, h, rfl⟩)
  have hc := FamilySpace.continuous_action (Q := Q) fun J hJ => hJ.1
  have hev := hK.eventually_forall_of_forall_eventually (x₀ := q)
    (P := fun (J : Q) (c : puncturedTriangle × (Fin d → S)) => ∀ v w : Fin d → ℂ, v ≠ 0 →
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
          SymmetricProductSpace.mk c.2 w =
        J.1 c.1 (SymmetricProductSpace.mk c.2)
          (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
            SymmetricProductSpace.mk c.2 v) →
      0 < ∑ k, g.inner (c.2 k) (Complex.I * v k) (w k)) fun c hcK => by
    obtain ⟨D, hD, hev⟩ := exists_eventually_sum_sq_le_taming g
      (J := fun l : Q × puncturedTriangle => l.1.1 l.2) hc (l₀ := (q, c.1)) (hinj c.2 hcK.2)
      fun v w hv hw => (hn₀ c.1 c.1.2).2.2 0 (by simp) c.2 hcK.2 v w hv hw
    have hcont : Continuous fun z : Q × (puncturedTriangle × (Fin d → S)) =>
        ((z.1, z.2.1), z.2.2) :=
      (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
    filter_upwards [(hcont.continuousAt (x := (q, c))).eventually hev] with z hz v w hv hw
    have hpos : 0 < ∑ k, (g.inner (z.2.2 k) (v k) (v k) + g.inner (z.2.2 k) (w k) (w k)) := by
      rw [Finset.sum_add_distrib]
      refine add_pos_of_pos_of_nonneg (sum_inner_self_pos g z.2.2 hv) ?_
      by_cases hw0 : w = 0
      · subst hw0
        exact (Finset.sum_eq_zero fun k _ => map_zero (g.inner (z.2.2 k) (0 : ℂ))).ge
      · exact (sum_inner_self_pos g z.2.2 hw0).le
    by_contra hneg
    exact absurd (hz v w hw) (not_le.2
      ((mul_nonpos_of_nonneg_of_nonpos hD.le (not_lt.1 hneg)).trans_lt hpos))
  refine eventually_map.2 (hev.mono fun J hJ => (isTriangleFamily_iff hdab hdbc).2 ⟨J.2, ?_⟩)
  intro z hz
  refine ⟨⟨fun _ _ x v => ((J.2.2 z hz x).1 v).1, ?_⟩,
    fun _ _ x hx v => ((J.2.2 z hz x).1 v).2 hx, fun s _ p hp v w hv hw => ?_⟩
  · exact (Scaling.contMDiffOn_of_coefficients_param J.2.1).comp
      (contMDiff_const.prodMk contMDiff_snd).contMDiffOn fun _ _ => ⟨hz, mem_univ _⟩
  by_cases hzC : z ∈ C
  · exact hJ (⟨z, hz⟩, p) ⟨hzC, hp⟩ v w hv hw
  · have he : J.1 z = J₀ z := by
      funext x
      simp only [hC, Set.mem_sdiff, hz.1, true_and, not_not, mem_union, mem_preimage] at hzC
      rcases hzC with (h | h) | h
      · exact ((J.2.2 z hz x).2.1 h).trans ((hJ₀Q.2 z hz x).2.1 h).symm
      · exact ((J.2.2 z hz x).2.2.1 h).trans ((hJ₀Q.2 z hz x).2.2.1 h).symm
      · exact ((J.2.2 z hz x).2.2.2 h).trans ((hJ₀Q.2 z hz x).2.2.2 h).symm
    exact (hn₀ z hz).2.2 0 (by simp) p hp v w hv (he ▸ hw)

/-- **The families over the triangle of a corner size form a Baire space.** -/
theorem baireSpace_isTriangleFamily [CompactSpace S]
    (hdab : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g)
    (hdbc : IsNearlySymmetric.Data SymmetricProductSpace.mk b c B V g) :
    BaireSpace {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
      IsTriangleFamily a b c B V g Jab Jbc Jac T J} := by
  set Q := FamilySpace.smoothFamilies (Fin d → ℂ) (triangleValues V Jab Jbc Jac T)
  set P := {J : FamilySpace.Family (Fin d → ℂ) (SymmetricProductSpace S d) |
    IsTriangleFamily a b c B V g Jab Jbc Jac T J}
  have hPQ : P ⊆ Q := fun J hJ => ((isTriangleFamily_iff hdab hdbc).1 hJ).1
  have : CompactSpace (SymmetricProductSpace S d) :=
    ⟨(SymmetricProductSpace.mk_surjective (S := S) (d := d)).range_eq ▸
      isCompact_range (ContinuousMap.continuous _)⟩
  have : BaireSpace Q :=
    FamilySpace.baireSpace_smoothFamilies fun z _ x => isClosed_triangleValues z x
  have ho : IsOpen {J : Q | J.1 ∈ P} := isOpen_iff_mem_nhds.2 fun J hJ => by
    have h := eventually_isTriangleFamily hdab hdbc hJ
    rw [nhdsWithin_eq_map_subtype_coe (hPQ hJ)] at h
    exact h
  have : BaireSpace {J : Q | J.1 ∈ P} := ho.baireSpace
  let e : {J : Q | J.1 ∈ P} ≃ₜ P :=
    { toFun := fun J => ⟨J.1.1, J.2⟩
      invFun := fun J => ⟨⟨J.1, hPQ J.2⟩, J.2⟩
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact e.baireSpace

/-- **Families over the triangle exist** for every corner size. -/
theorem exists_isTriangleFamily
    (hdab : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g)
    (hdbc : IsNearlySymmetric.Data SymmetricProductSpace.mk b c B V g)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jac) (hT : 1 ≤ T) :
    ∃ J, IsTriangleFamily a b c B V g Jab Jbc Jac T J := by
  obtain ⟨J, hs, hn, he⟩ :=
    exists_family_with_ends hdab.2.2.2.1 hdab.2.2.2.2.2.2 hab hbc hac
  exact ⟨J, hs, fun z hz => ⟨⟨hdab, hn z hz⟩, hdbc, hn z hz⟩, fun z hz h => (he T hT z hz).1 h,
    fun z hz h => (he T hT z hz).2.1 h, fun z hz h => (he T hT z hz).2.2 h⟩

/-- Countably many open dense sets of families of each corner size give a generic property. -/
theorem holdsForGenericTriangleFamily_of_forall_dense [CompactSpace S] {ι : Type*} [Countable ι]
    (hdab : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g)
    (hdbc : IsNearlySymmetric.Data SymmetricProductSpace.mk b c B V g)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jac)
    {P : (ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}
    (O : ∀ T : ℝ, ι → Set {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
        IsTriangleFamily a b c B V g Jab Jbc Jac T J})
    (ho : ∀ T, 1 ≤ T → ∀ i, IsOpen (O T i)) (hd : ∀ T, 1 ≤ T → ∀ i, Dense (O T i))
    (hP : ∀ T, 1 ≤ T → ∀ J, (∀ i, J ∈ O T i) → P J.1) :
    HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac P := fun T hT => by
  have := baireSpace_isTriangleFamily (Jab := Jab) (Jbc := Jbc) (Jac := Jac) (T := T) hdab hdbc
  exact ⟨exists_isTriangleFamily hdab hdbc hab hbc hac hT, ⋂ i, O T i,
    IsGδ.iInter fun i => (ho T hT i).isGδ, dense_iInter_of_isOpen (ho T hT) (hd T hT),
    fun J hJ => hP T hT J (mem_iInter.1 hJ)⟩

/-- Countably many properties that hold for generic families hold for a generic one together. -/
theorem holdsForGenericTriangleFamily_forall [CompactSpace S] {ι : Type*} [Countable ι]
    (hdab : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g)
    (hdbc : IsNearlySymmetric.Data SymmetricProductSpace.mk b c B V g)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jac)
    {P : ι → (ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}
    (h : ∀ i, HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac (P i)) :
    HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac fun J => ∀ i, P i J := fun T hT => by
  have := baireSpace_isTriangleFamily (Jab := Jab) (Jbc := Jbc) (Jac := Jac) (T := T) hdab hdbc
  choose G hGδ hG hP using fun i => (h i T hT).2
  exact ⟨exists_isTriangleFamily hdab hdbc hab hbc hac hT, ⋂ i, G i, IsGδ.iInter hGδ,
    dense_iInter_of_Gδ hGδ hG, fun J hJ i => hP i J (mem_iInter.1 hJ i)⟩

end FloerAnalysis
