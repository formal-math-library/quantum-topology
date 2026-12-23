import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Classes
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Member.ExtremumDisc

/-!
# The centre of a family with an extremum form

A family with an extremum form has at most one critical point of the last time in each member.
When each member has one, these are the centres: a continuous section, which is natural in the
pieces that keep them.  The members are connected, so each lies in the part of its centre.  A family
over a simplex with one centre has one in each member.

## Main definitions

* `CobordismLow.Sites.IsCentre`, `CobordismLow.Sites.centre`.
* `CobordismLow.Sites.IsExtremum`: an extremum form with a centre in each member.

## Main results

* `CobordismLow.Sites.IsExtremum.exists_coords`: the centres in the coordinates of the form.
* `CobordismLow.Sites.IsExtremum.of_exists`: one centre gives one in each member.
* `CobordismLow.Sites.IsExtremum.mem_part_iff`: members lie in one part.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism
open CobordismLow.DimensionTwo.Framed (labelType)
open scoped Topology

noncomputable section

namespace CobordismLow.Sites

variable {m m' : ℕ} {k k' : Fin 2 → ℕ} {a b : SimplexCategory}
  (σ : StructuredFamily (fieldStructure labelType) m k a)

/-- A point of the member at a parameter at which it does not submerse onto the last time. -/
def IsCentre (e : Ambient 2) (s : Canon.TopologicalSimplex a.len) : Prop :=
  (e, s) ∈ σ.family.total ∧ ¬ SurjectsOntoTimesFrom (verticalTangent σ.family.total (e, s)) 1

/-- A chosen such point, the centre when there is exactly one. -/
def centre (s : Canon.TopologicalSimplex a.len) : Ambient 2 :=
  Classical.epsilon fun e ↦ IsCentre σ e s

/-- An extremum form on the whole family, with a centre in each member. -/
structure IsExtremum (ε : ℝ) : Prop where
  /-- The form. -/
  form : IsExtremumForm ε σ.family.total univ
  /-- The centres exist. -/
  exists_centre : ∀ s, ∃ e, IsCentre σ e s

variable {σ} {ε : ℝ} {N : ℕ} {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
  {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
  {F : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → ℝ}

/-- In the coordinates of a form the centres are the zeros of the differential. -/
theorem isCentre_iff (h : IsPatchOf σ.family.total univ dom φ) (hF : IsSmoothAlongFibres F univ)
    (ht : ∀ q ∈ dom, (φ q).2 1 = F q) {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len}
    (hq : q ∈ dom) : IsCentre σ (inclLinear 2 N (φ q)) q.2 ↔ fibreDeriv F q = 0 := by
  have hp : (inclLinear 2 N (φ q), q.2) = inclPoint N (φ q, q.2) := (inclPoint_eq (φ q, q.2)).symm
  rw [IsCentre, hp, h.not_surjects_iff hq (fun x hx ↦ ht (x, q.2) hx) (hF.hasFDerivAt trivial)]
  exact and_iff_right (h.mem_inter hq).2

/-- Each point of the family is a point of the patch. -/
theorem exists_param (h : IsPatchOf σ.family.total univ dom φ) {e : Ambient 2}
    {s : Canon.TopologicalSimplex a.len} (he : (e, s) ∈ σ.family.total) :
    ∃ x, (x, s) ∈ dom ∧ inclLinear 2 N (φ (x, s)) = e := by
  obtain ⟨⟨x, s'⟩, hq, hqe⟩ : (e, s) ∈ (fun q ↦ inclPoint N (φ q, q.2)) '' dom := by
    rw [h.image_eq]
    exact ⟨trivial, he⟩
  simp only [inclPoint_eq, Prod.mk.injEq] at hqe
  obtain ⟨he', rfl⟩ := hqe
  exact ⟨x, hq, he'⟩

/-- A member with an extremum form has at most one centre. -/
theorem eq_of_isCentre (hform : IsExtremumForm ε σ.family.total univ) {e e' : Ambient 2}
    {s : Canon.TopologicalSimplex a.len} (he : IsCentre σ e s) (he' : IsCentre σ e' s) :
    e = e' := by
  obtain ⟨N, dom, φ, F, h, hF, hsign, ht⟩ := hform
  obtain ⟨x, hx, rfl⟩ := exists_param h he.1
  obtain ⟨y, hy, rfl⟩ := exists_param h he'.1
  rw [eq_of_extremum_critical hF hsign ((isCentre_iff h hF ht hx).1 he)
    ((isCentre_iff h hF ht hy).1 he')]

/-- The zeros of the differential of a form in the patch form a compact set. -/
theorem isCompact_critical (h : IsPatchOf σ.family.total univ dom φ)
    (hF : IsSmoothAlongFibres F univ) (ht : ∀ q ∈ dom, (φ q).2 1 = F q) :
    IsCompact {q | q ∈ dom ∧ fibreDeriv F q = 0} := by
  have : CompactSpace (Canon.TopologicalSimplex a.len) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (a.len + 1)))
  obtain ⟨R, hR⟩ := σ.family.intervals.exists_abs_le
  set K : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) :=
    {q | ∀ i, q.1 i ∈ Icc ((σ.family.intervals i).hi 0 q.2)
      ((σ.family.intervals i).lo (Fin.last _) q.2)}
  have hKI : K ⊆ σ.family.intervals.box := fun q hq i ↦
    ⟨((σ.family.intervals i).lo_lt_hi 0 q.2).trans_le (hq i).1,
      (hq i).2.trans_lt ((σ.family.intervals i).lo_lt_hi _ q.2)⟩
  have hKc : IsClosed K := by
    simp only [K, Set.ofPred_forall, mem_Icc, Set.ofPred_and]
    exact isClosed_iInter fun i ↦ (isClosed_le
      (((σ.family.intervals i).continuous_hi 0).comp continuous_snd) (by fun_prop)).inter
      (isClosed_le (by fun_prop)
        (((σ.family.intervals i).continuous_lo (Fin.last _)).comp continuous_snd))
  have hK : IsCompact K :=
    ((isCompact_univ_pi fun _ : Fin 2 ↦ isCompact_Icc (a := -R) (b := R)).prod
      isCompact_univ).of_isClosed_subset hKc fun q hq ↦ ⟨fun i _ ↦
        ⟨(neg_le_of_abs_le (hR i q.2).1).trans ((hKI hq i).1.le),
          (hKI hq i).2.le.trans (le_of_abs_le (hR i q.2).2)⟩, trivial⟩
  have hC := h.isCompact_inter σ.family.isBordismFamily_total hK hKI
  have hD : Continuous (fibreDeriv F) :=
    continuousOn_univ.1 (hF.fibreDeriv isOpen_univ).continuousOn
  refine (congrArg IsCompact (Set.ext fun q ↦ ?_)).mpr
    (hC.inter_right (isClosed_eq hD continuous_const : IsClosed {q | fibreDeriv F q = 0}))
  refine ⟨fun ⟨hq, hq'⟩ ↦ ⟨⟨hq, fun i ↦ ?_⟩, hq'⟩, fun ⟨hq, hq'⟩ ↦ ⟨hq.1, hq'⟩⟩
  obtain ⟨hmem, hns⟩ := (isCentre_iff h hF ht hq).2 hq'
  have hb := isBetween_of_not_surjects hmem (Fin.le_last i) hns
  have hbox := σ.family.isBordismFamily_total.mem_box _ hmem i
  exact ⟨le_of_not_ge fun hle ↦ hb 0 ⟨hbox.1.le, hle⟩,
    le_of_not_ge fun hle ↦ hb _ ⟨hle, hbox.2.le⟩⟩

/-- Next to a member with a centre the members have centres. -/
theorem eventually_exists_critical (h : IsPatchOf σ.family.total univ dom φ)
    (hF : IsSmoothAlongFibres F univ)
    (hsign : ∀ q v, v ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv F) q v v)
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len} (hq : q ∈ dom)
    (hq' : fibreDeriv F q = 0) :
    ∀ᶠ s in 𝓝 q.2, ∃ x, (x, s) ∈ dom ∧ fibreDeriv F (x, s) = 0 := by
  have : CompactSpace (Canon.TopologicalSimplex a.len) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (a.len + 1)))
  have hε : ε ≠ 0 := fun h0 ↦ by
    simpa [h0] using hsign q (fun _ ↦ 1) (Function.ne_iff.2 ⟨0, one_ne_zero⟩)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (h.isOpen.mem_nhds hq)
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  have hcont : Continuous F := continuousOn_univ.1 hF.continuousOn
  have hsphere : IsCompact (Metric.sphere q.1 r) := isCompact_sphere _ _
  have hev : ∀ᶠ s in 𝓝 q.2, ∀ x ∈ Metric.sphere q.1 r, ε * F (q.1, s) < ε * F (x, s) := by
    refine hsphere.eventually_forall_of_forall_eventually fun x hx ↦ ?_
    have hne : x ≠ q.1 := fun e ↦ hr.ne' (by
      rw [e, Metric.mem_sphere, dist_self] at hx
      exact hx.symm)
    have hlt := extremum_lt hF hsign hq' hne
    have h₁ : Continuous fun z : Canon.TopologicalSimplex a.len × (Fin 2 → ℝ) ↦
        ε * F (q.1, z.1) := by fun_prop
    have h₂ : Continuous fun z : Canon.TopologicalSimplex a.len × (Fin 2 → ℝ) ↦
        ε * F (z.2, z.1) := by fun_prop
    exact h₁.continuousAt.eventually_lt h₂.continuousAt hlt
  filter_upwards [hV, hev] with s hsV hs
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall q.1 r).exists_isMinOn
    ⟨q.1, Metric.mem_closedBall_self hr.le⟩ (f := fun x ↦ ε * F (x, s))
    ((continuous_const.mul (hcont.comp (Continuous.prodMk_left s))).continuousOn)
  have hxball : x ∈ Metric.ball q.1 r := by
    rcases (Metric.mem_closedBall.1 hx).lt_or_eq with h₁ | h₁
    · exact h₁
    · exact absurd (hmin (Metric.mem_closedBall_self hr.le)) (not_le.2 (hs x h₁))
  refine ⟨x, hUV ⟨hrU hx, hsV⟩, ?_⟩
  have hloc : IsLocalMin (fun x ↦ ε * F (x, s)) x :=
    hmin.isLocalMin (mem_of_superset (Metric.isOpen_ball.mem_nhds hxball)
      Metric.ball_subset_closedBall)
  have hd := hloc.hasFDerivAt_eq_zero ((hF.hasFDerivAt (q := (x, s)) trivial).const_mul ε)
  exact (smul_eq_zero_iff_right hε).1 hd

/-- A family over a simplex with an extremum form and one centre has one in each member. -/
theorem IsExtremum.of_exists (hform : IsExtremumForm ε σ.family.total univ)
    {e₀ : Ambient 2} {s₀ : Canon.TopologicalSimplex a.len} (he₀ : IsCentre σ e₀ s₀) :
    IsExtremum σ ε where
  form := hform
  exists_centre := by
    obtain ⟨N, dom, φ, F, h, hF, hsign, ht⟩ := hform
    set A : Set (Canon.TopologicalSimplex a.len) :=
      Prod.snd '' {q | q ∈ dom ∧ fibreDeriv F q = 0}
    have hA : ∀ s ∈ A, ∃ e, IsCentre σ e s := by
      rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩
      exact ⟨_, (isCentre_iff h hF ht hq).2 hq'⟩
    have hclopen : IsClopen A := by
      refine ⟨((isCompact_critical h hF ht).image continuous_snd).isClosed,
        isOpen_iff_mem_nhds.2 ?_⟩
      rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩
      filter_upwards [eventually_exists_critical h hF hsign hq hq'] with s hs
      obtain ⟨x, hx, hx'⟩ := hs
      exact ⟨(x, s), ⟨hx, hx'⟩, rfl⟩
    have hne : A.Nonempty := by
      obtain ⟨x, hx, rfl⟩ := exists_param h he₀.1
      exact ⟨s₀, (x, s₀), ⟨hx, (isCentre_iff h hF ht hx).1 he₀⟩, rfl⟩
    have : PreconnectedSpace (Canon.TopologicalSimplex a.len) :=
      Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (a.len + 1))).isPreconnected
    exact fun s ↦ hA s (hclopen.eq_univ hne ▸ trivial)

namespace IsExtremum

variable (hσ : IsExtremum σ ε)
include hσ

/-- The centre is a centre. -/
theorem isCentre_centre (s : Canon.TopologicalSimplex a.len) : IsCentre σ (centre σ s) s :=
  Classical.epsilon_spec (hσ.exists_centre s)

/-- The centre is the only one. -/
theorem eq_centre {e : Ambient 2} {s : Canon.TopologicalSimplex a.len} (he : IsCentre σ e s) :
    e = centre σ s :=
  eq_of_isCentre hσ.form he (hσ.isCentre_centre s)

/-- In the coordinates of a form the centres are a continuous section. -/
theorem exists_coords (h : IsPatchOf σ.family.total univ dom φ) (hF : IsSmoothAlongFibres F univ)
    (hsign : ∀ q v, v ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv F) q v v)
    (ht : ∀ q ∈ dom, (φ q).2 1 = F q) :
    ∃ x₀ : C(Canon.TopologicalSimplex a.len, Fin 2 → ℝ), ∀ s, (x₀ s, s) ∈ dom ∧
      fibreDeriv F (x₀ s, s) = 0 ∧ inclLinear 2 N (φ (x₀ s, s)) = centre σ s := by
  choose x₀ hx₀ hxc using fun s ↦ exists_param h (hσ.isCentre_centre s).1
  have hcrit : ∀ s, fibreDeriv F (x₀ s, s) = 0 := fun s ↦
    (isCentre_iff h hF ht (hx₀ s)).1 (show IsCentre σ _ s by
      rw [hxc s]
      exact hσ.isCentre_centre s)
  refine ⟨⟨x₀, continuous_iff_isClosed.2 fun C hC ↦ ?_⟩, fun s ↦ ⟨hx₀ s, hcrit s, hxc s⟩⟩
  have he : x₀ ⁻¹' C =
      Prod.snd '' ({q | q ∈ dom ∧ fibreDeriv F q = 0} ∩ Prod.fst ⁻¹' C) := by
    ext s
    refine ⟨fun hs ↦ ⟨(x₀ s, s), ⟨⟨hx₀ s, hcrit s⟩, hs⟩, rfl⟩, ?_⟩
    rintro ⟨q, ⟨⟨-, hq⟩, hqC⟩, rfl⟩
    show x₀ q.2 ∈ C
    rwa [eq_of_extremum_critical hF hsign (hcrit q.2) hq]
  rw [he]
  exact (((isCompact_critical h hF ht).inter_right (hC.preimage continuous_fst)).image
    continuous_snd).isClosed

/-- The centres move continuously. -/
theorem continuous_centre : Continuous (centre σ) := by
  obtain ⟨N, dom, φ, F, h, hF, hsign, ht⟩ := hσ.form
  obtain ⟨x₀, hx₀⟩ := hσ.exists_coords h hF hsign ht
  refine ((inclLinear 2 N).continuous.comp (h.smooth.continuousOn.comp_continuous
    (x₀.continuous.prodMk continuous_id) fun s ↦ (hx₀ s).1)).congr fun s ↦ ?_
  exact (hx₀ s).2.2

end IsExtremum

variable {τ : StructuredFamily (fieldStructure labelType) m' k' b} {i : ℕ}
  {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}

/-- A piece which keeps the centres has an extremum form with the same centres. -/
theorem IsExtremum.piece (hσ : IsExtremum σ ε) (hτ : Stage.IsPiece i σ τ u)
    (hc : ∀ s, (centre σ (u s), s) ∈ τ.family.total) :
    IsExtremum τ ε ∧ ∀ s, centre τ s = centre σ (u s) := by
  have hform : IsExtremumForm ε τ.family.total univ := by
    simpa using hσ.form.piece hτ
  have key : ∀ s, IsCentre τ (centre σ (u s)) s := fun s ↦
    ⟨hc s, by rw [hτ.verticalTangent_eq (hc s)]; exact (hσ.isCentre_centre (u s)).2⟩
  exact ⟨⟨hform, fun s ↦ ⟨_, key s⟩⟩, fun s ↦
    (eq_of_isCentre hform (key s)
      (Classical.epsilon_spec (p := fun e ↦ IsCentre τ e s) ⟨_, key s⟩)).symm⟩

/-- A member with an extremum form and a centre lies in the part of its centre. -/
theorem IsExtremum.mem_part_iff (hσ : IsExtremum σ ε) {β : Fin m}
    {s : Canon.TopologicalSimplex a.len} (hc : (centre σ s, s) ∈ σ.family.part β) (γ : Fin m)
    (e : Ambient 2) : (e, s) ∈ σ.family.part γ ↔ (e, s) ∈ σ.family.total ∧ γ = β := by
  obtain ⟨N, dom, φ, F, h, hF, hsign, ht⟩ := hσ.form
  obtain ⟨x₀, hx₀⟩ := hσ.exists_coords h hF hsign ht
  have := h.contractibleSpace_extremum hF hsign ht (hx₀ s).1 (hx₀ s).2.1
  let f : {x | (x, s) ∈ dom} → σ.family.total := fun x ↦
    ⟨(inclLinear 2 N (φ (x.1, s)), s), by
      have := (h.mem_inter x.2).2
      rwa [inclPoint_eq] at this⟩
  have hf : Continuous f := Continuous.subtype_mk
    (((inclLinear 2 N).continuous.comp (h.smooth.continuousOn.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) fun x ↦ x.2)).prodMk continuous_const) _
  let P : Fin m → Set {x | (x, s) ∈ dom} := fun β ↦
    {x | (f x : Point 2 a.len) ∈ σ.family.part β}
  have hopen : ∀ β, IsOpen (P β) := fun β ↦ isOpen_iff_mem_nhds.2 fun x hx ↦ by
    have hnear := IsBordismFamily.eventually_eq_or_notMem σ.family.isBordismFamily
      σ.family.disjoint (𝟙 a) (β := β) (p := (f x : Point 2 a.len))
      (by rw [TopologicalSimplex.map_id]; exact hx)
      (by rw [TopologicalSimplex.map_id]; exact (σ.family.isBordismFamily β).mem_box _ hx)
    filter_upwards [(continuous_subtype_val.comp hf).continuousAt.eventually hnear] with y hy
    obtain ⟨β', hy'⟩ := mem_iUnion.1 (f y).2
    rcases hy β' with rfl | hne
    · exact hy'
    · exact (hne (by rw [TopologicalSimplex.map_id]; exact hy')).elim
  have huniv : P β = univ := IsClopen.eq_univ
    ⟨isOpen_compl_iff.1 <| (congrArg IsOpen (Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩)).mpr
      (isOpen_biUnion fun γ (_ : γ ∈ {γ | γ ≠ β}) ↦ hopen γ), hopen β⟩
    ⟨⟨x₀ s, (hx₀ s).1⟩, show (inclLinear 2 N (φ (x₀ s, s)), s) ∈ σ.family.part β by
      rwa [(hx₀ s).2.2]⟩
  rotate_left
  · obtain ⟨γ', hγ'⟩ := mem_iUnion.1 (f x).2
    exact mem_iUnion₂.2 ⟨γ', fun e ↦ hx (e ▸ hγ'), hγ'⟩
  · obtain ⟨γ', hne, hγ'⟩ := mem_iUnion₂.1 hx
    exact disjoint_left.1 (σ.family.disjoint hne) hγ'
  refine ⟨fun hγ ↦ ⟨σ.family.mem_total_of_mem_part hγ, ?_⟩, fun ⟨he, hγ⟩ ↦ ?_⟩
  all_goals
    obtain ⟨x, hx, rfl⟩ := exists_param h (e := e) (s := s)
      (by first | exact he | exact σ.family.mem_total_of_mem_part hγ)
    have hxβ : (inclLinear 2 N (φ (x, s)), s) ∈ σ.family.part β :=
      (huniv ▸ trivial : (⟨x, hx⟩ : {x | (x, s) ∈ dom}) ∈ P β)
  · by_contra hne
    exact disjoint_left.1 (σ.family.disjoint hne) hγ hxβ
  · exact hγ ▸ hxβ

end CobordismLow.Sites
