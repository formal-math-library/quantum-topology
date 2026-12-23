import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.MovingGrid
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Kan
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.FamilyImage

/-!
# Families of bordisms parametrised by open model domains

Patches are open sets of `ℝ^n`, moving with a parameter, mapped into `ℝ^N × ℝ^n` with the times as
second component.  They are placed in a grid when they are jointly injective immersions, smooth
along fibres, proper over the box, bounded, and submersive onto the last times over the intervals.
Their images are then families of bordisms, framed by the frames of the domains.  A member in
normal form is of this kind, and nothing is asked at the edge of the box, unlike for sheets on
compact domains.

## Main definitions

* `CobordismLow.Patches`, `CobordismLow.Patches.IsPlaced`.
* `CobordismLow.Patches.IsPlaced.family`, `CobordismLow.Patches.IsPlaced.framing`: the framed
  family over a simplex of parameters.

## Main results

* `CobordismLow.Patches.IsPlaced.isBordismFamily_piece`.
* `CobordismLow.Patches.IsPlaced.vec_framing`: its vectors.
-/

open CategoryTheory Set Filter Topology Function Canon.Bordism

namespace CobordismLow

/-- Finitely many labelled patches over a space of parameters: open domains, their maps to
`ℝ^N × ℝ^n` and frames of the domains. -/
structure Patches (P : Type*) [TopologicalSpace P] (n m : ℕ) where
  /-- The number of patches. -/
  num : ℕ
  /-- The number of coordinates of `ℝ^∞` used. -/
  coords : ℕ
  /-- The label of a patch. -/
  label : Fin num → Fin m
  /-- The domains, moving with the parameter. -/
  dom : Fin num → Set ((Fin n → ℝ) × P)
  /-- The points of a patch, the times second. -/
  param : Fin num → (Fin n → ℝ) × P → (Fin coords → ℝ) × (Fin n → ℝ)
  /-- The framing, in the coordinates of the domain. -/
  frame : Fin num → (Fin n → ℝ) × P → Fin n → Fin n → ℝ

namespace Patches

variable {P : Type*} [TopologicalSpace P] {n m : ℕ} (A : Patches P n m)

/-- The point of a patch in the ambient space. -/
noncomputable def point (i : Fin A.num) (q : (Fin n → ℝ) × P) : Ambient n :=
  inclLinear n A.coords (A.param i q)

/-- The times of a point of a patch. -/
def time (i : Fin A.num) (q : (Fin n → ℝ) × P) : Fin n → ℝ := (A.param i q).2

/-- The derivative of a patch along its domain. -/
noncomputable def deriv (i : Fin A.num) (q : (Fin n → ℝ) × P) :
    (Fin n → ℝ) →L[ℝ] (Fin A.coords → ℝ) × (Fin n → ℝ) :=
  fibreDeriv (A.param i) q

/-- The patches are placed in a grid: jointly injective immersions with independent frames, over
the box, proper over it, bounded, and submersive onto the last times over the intervals. -/
structure IsPlaced {k : Fin n → ℕ} (D : MovingGrid P k) : Prop where
  isOpen : ∀ i, IsOpen (A.dom i)
  smooth : ∀ i, IsSmoothAlongFibres (A.param i) (A.dom i)
  continuousOn_frame : ∀ i, ContinuousOn (A.frame i) (A.dom i)
  inj : ∀ {s : P} {i i' : Fin A.num} {u u' : Fin n → ℝ}, (u, s) ∈ A.dom i → (u', s) ∈ A.dom i' →
    A.param i (u, s) = A.param i' (u', s) → i = i' ∧ u = u'
  injective_deriv : ∀ {i q}, q ∈ A.dom i → Injective (A.deriv i q)
  frame_indep : ∀ {i q}, q ∈ A.dom i → LinearIndependent ℝ (A.frame i q)
  mem_span : ∀ {i q}, q ∈ A.dom i → A.time i q ∈ D.span q.2
  proper : ∀ i, ∀ K : Set ((Fin n → ℝ) × P), IsCompact K → (∀ q ∈ K, q.1 ∈ D.span q.2) →
    IsCompact {q | q ∈ A.dom i ∧ (A.time i q, q.2) ∈ K}
  bounded : ∀ i, Bornology.IsBounded ((fun q ↦ (A.param i q).1) '' A.dom i)
  regular : ∀ {i q}, q ∈ A.dom i → ∀ r j, A.time i q r ∈ Icc (D.lo r j q.2) (D.hi r j q.2) →
    ∀ w : Fin n → ℝ, ∃ v, ∀ r', r ≤ r' → (A.deriv i q v).2 r' = w r'

variable {l : ℕ} (g : C(Canon.TopologicalSimplex l, P))

/-- A patch, a point of the space of its domain and a point of the simplex. -/
abbrev Index (l : ℕ) : Type := Fin A.num × (Fin n → ℝ) × Canon.TopologicalSimplex l

/-- The indices whose points lie in the domains over a simplex of parameters. -/
def support : Set (A.Index l) := {x | (x.2.1, g x.2.2) ∈ A.dom x.1}

/-- The point of `ℝ^N × ℝ^n` with parameter under an index. -/
def traceMap (x : A.Index l) :
    ((Fin A.coords → ℝ) × (Fin n → ℝ)) × Canon.TopologicalSimplex l :=
  (A.param x.1 (x.2.1, g x.2.2), x.2.2)

/-- The point with parameter under an index. -/
noncomputable def pointMap (x : A.Index l) : Point n l :=
  inclPoint A.coords (A.traceMap g x)

/-- The point under an index, by its components. -/
theorem pointMap_eq (x : A.Index l) :
    A.pointMap g x = (A.point x.1 (x.2.1, g x.2.2), x.2.2) := by
  rw [pointMap, traceMap, inclPoint_eq]
  rfl

/-- The points of some of the patches. -/
def piece (Q : Fin A.num → Prop) : Set (Point n l) :=
  A.pointMap g '' {x | x ∈ A.support g ∧ Q x.1}

/-- A point of a piece is a point of a patch at its parameter. -/
theorem mem_piece_iff (Q : Fin A.num → Prop) (p : Point n l) :
    p ∈ A.piece g Q ↔ ∃ i u, Q i ∧ (u, g p.2) ∈ A.dom i ∧ A.point i (u, g p.2) = p.1 := by
  constructor
  · rintro ⟨⟨i, u, s⟩, ⟨hu, hQ⟩, rfl⟩
    rw [pointMap_eq]
    exact ⟨i, u, hQ, hu, rfl⟩
  · rintro ⟨i, u, hQ, hu, he⟩
    refine ⟨(i, u, p.2), ⟨hu, hQ⟩, ?_⟩
    rw [pointMap_eq]
    exact Prod.ext he rfl

/-- Points of a piece have no coordinates beyond those used. -/
theorem apply_eq_zero_of_mem_piece {Q : Fin A.num → Prop} {p : Point n l} (hp : p ∈ A.piece g Q)
    (j : ℕ) (hj : A.coords ≤ j) : p.1.1 j = 0 := by
  obtain ⟨i, u, -, -, he⟩ := (A.mem_piece_iff g Q p).1 hp
  rw [← he]
  simp [point, inclLinear, not_lt.2 hj]

/-- A point of `ℝ^N × ℝ^n` is in a piece exactly when it is a point of a patch. -/
theorem inclPoint_mem_piece_iff (Q : Fin A.num → Prop)
    (q : ((Fin A.coords → ℝ) × (Fin n → ℝ)) × Canon.TopologicalSimplex l) :
    inclPoint A.coords q ∈ A.piece g Q ↔
      ∃ i u, Q i ∧ (u, g q.2) ∈ A.dom i ∧ A.param i (u, g q.2) = q.1 := by
  rw [mem_piece_iff, inclPoint_eq]
  exact exists_congr fun i ↦ exists_congr fun u ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    (LeftInverse.injective projLinear_inclLinear).eq_iff

variable {A} {k : Fin n → ℕ} {D : MovingGrid P k} (hA : A.IsPlaced D)
include hA

/-- Maps continuous on the domains are continuous at the supported indices. -/
theorem IsPlaced.continuousAt_comp {X : Type*} [TopologicalSpace X]
    {F : Fin A.num → (Fin n → ℝ) × P → X} (hF : ∀ i, ContinuousOn (F i) (A.dom i))
    {x : A.Index l} (hx : x ∈ A.support g) :
    ContinuousAt (fun z : A.Index l ↦ F z.1 (z.2.1, g z.2.2)) x :=
  continuousAt_prod_of_discrete_left.2 <| ((hF x.1).continuousAt ((hA.isOpen x.1).mem_nhds hx)).comp
    (f := fun y : (Fin n → ℝ) × Canon.TopologicalSimplex l ↦ (y.1, g y.2)) (by fun_prop)

/-- The map to `ℝ^N × ℝ^n` is continuous at the supported indices. -/
theorem IsPlaced.continuousAt_traceMap {x : A.Index l} (hx : x ∈ A.support g) :
    ContinuousAt (A.traceMap g) x :=
  (hA.continuousAt_comp g (fun i ↦ (hA.smooth i).continuousOn) hx).prodMk (by fun_prop)

/-- Supported indices with one point are equal. -/
theorem IsPlaced.injOn_traceMap : InjOn (A.traceMap g) (A.support g) := by
  rintro ⟨i, u, s⟩ hu ⟨i', u', s'⟩ hu' e
  obtain ⟨e₁, rfl⟩ := Prod.ext_iff.1 e
  obtain ⟨rfl, rfl⟩ := hA.inj hu hu' e₁
  rfl

/-- Along a map of parameters, the points of a domain with times in a compact part of the box
form a compact set. -/
theorem IsPlaced.isCompact_comap_time [T2Space P] {Q : Type*} [TopologicalSpace Q] [T2Space Q]
    (φ : C(Q, P)) (i : Fin A.num) {K : Set ((Fin n → ℝ) × Q)} (hK : IsCompact K)
    (hKbox : ∀ q ∈ K, q.1 ∈ D.span (φ q.2)) :
    IsCompact {y : (Fin n → ℝ) × Q |
      (y.1, φ y.2) ∈ A.dom i ∧ (A.time i (y.1, φ y.2), y.2) ∈ K} := by
  let ψ : (Fin n → ℝ) × Q → (Fin n → ℝ) × P := fun q ↦ (q.1, φ q.2)
  have hψ : Continuous ψ := by fun_prop
  have hC := hA.proper i (ψ '' K) (hK.image hψ) (by
    rintro _ ⟨q, hq, rfl⟩
    exact hKbox q hq)
  set C := {q | q ∈ A.dom i ∧ (A.time i q, q.2) ∈ ψ '' K}
  have hsub : {y | ψ y ∈ A.dom i ∧ (A.time i (ψ y), y.2) ∈ K} =
      ψ ⁻¹' C ∩ (fun y ↦ (A.time i (ψ y), y.2)) ⁻¹' K :=
    Set.ext fun y ↦ ⟨fun h ↦ ⟨⟨h.1, _, h.2, rfl⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  refine ((hC.image continuous_fst).prod (hK.image continuous_snd)).of_isClosed_subset ?_
    fun y hy ↦ ⟨⟨ψ y, ⟨hy.1, _, hy.2, rfl⟩, rfl⟩, _, hy.2, rfl⟩
  show IsClosed {y | ψ y ∈ A.dom i ∧ (A.time i (ψ y), y.2) ∈ K}
  rw [hsub]
  refine ContinuousOn.preimage_isClosed_of_isClosed ?_ (hC.isClosed.preimage hψ) hK.isClosed
  exact ((continuous_snd.comp_continuousOn (hA.smooth i).continuousOn).comp hψ.continuousOn
    fun y hy ↦ hy.1).prodMk continuous_snd.continuousOn

/-- The supported indices with times in a compact part of the box form a compact set. -/
theorem IsPlaced.isCompact_inter_time [T2Space P] (Q : Fin A.num → Prop)
    {K : Set ((Fin n → ℝ) × Canon.TopologicalSimplex l)} (hK : IsCompact K)
    (hKbox : K ⊆ (D.grid g).box) :
    IsCompact ({x | x ∈ A.support g ∧ Q x.1 ∧ (A.time x.1 (x.2.1, g x.2.2), x.2.2) ∈ K} :
      Set (A.Index l)) := by
  have h : ({x | x ∈ A.support g ∧ Q x.1 ∧ (A.time x.1 (x.2.1, g x.2.2), x.2.2) ∈ K} :
      Set (A.Index l)) = ⋃ i ∈ {i | Q i}, ({i} : Set (Fin A.num)) ×ˢ
        {y | (y.1, g y.2) ∈ A.dom i ∧ (A.time i (y.1, g y.2), y.2) ∈ K} := by
    ext ⟨i, y⟩
    simp only [mem_iUnion, mem_prod, mem_singleton_iff, mem_ofPred_eq, support, exists_prop]
    exact ⟨fun h ↦ ⟨i, h.2.1, rfl, h.1, h.2.2⟩, fun ⟨_, hQ, e, h₁, h₂⟩ ↦ e ▸ ⟨h₁, hQ, h₂⟩⟩
  rw [h]
  exact (Set.toFinite _).isCompact_biUnion fun i _ ↦ isCompact_singleton.prod
    (hA.isCompact_comap_time g i hK fun q hq ↦ (D.mem_box_grid g).1 (hKbox hq))

/-- The points near a point of a patch come from the indices near its index. -/
theorem IsPlaced.eventually_mem [T2Space P] {x : A.Index l} (hx : x ∈ A.support g)
    {W : Set (A.Index l)} (hW : W ∈ 𝓝 x) :
    ∀ᶠ q in 𝓝 (A.traceMap g x), ∀ y ∈ A.support g, A.traceMap g y = q → y ∈ W := by
  obtain ⟨W', hW'W, hW', hxW'⟩ := mem_nhds_iff.1 hW
  have : CompactSpace (Canon.TopologicalSimplex l) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
  obtain ⟨K, hKnhds, hKbox, hK⟩ := local_compact_nhds
    ((IntervalGrid.isOpen_box (D.grid g)).mem_nhds
      (show (A.time x.1 (x.2.1, g x.2.2), x.2.2) ∈ (D.grid g).box from
        (D.mem_box_grid g).2 (hA.mem_span hx)))
  set C : Set (A.Index l) :=
    {y | y ∈ A.support g ∧ True ∧ (A.time y.1 (y.2.1, g y.2.2), y.2.2) ∈ K}
  have hC : IsCompact (C ∩ W'ᶜ) :=
    (hA.isCompact_inter_time g (fun _ ↦ True) hK hKbox).inter_right hW'.isClosed_compl
  have hbad : IsClosed (A.traceMap g '' (C ∩ W'ᶜ)) :=
    (hC.image_of_continuousOn fun y hy ↦
      (hA.continuousAt_traceMap g hy.1.1).continuousWithinAt).isClosed
  have hxbad : A.traceMap g x ∉ A.traceMap g '' (C ∩ W'ᶜ) := by
    rintro ⟨y, hy, he⟩
    exact hy.2 (hA.injOn_traceMap g hy.1.1 hx he ▸ hxW')
  have htime : Continuous fun q : ((Fin A.coords → ℝ) × (Fin n → ℝ)) ×
      Canon.TopologicalSimplex l ↦ (q.1.2, q.2) := by fun_prop
  filter_upwards [hbad.isOpen_compl.mem_nhds hxbad,
    htime.continuousAt.preimage_mem_nhds hKnhds] with q hq hqK y hy he
  by_contra hyW
  exact hq ⟨y, ⟨⟨hy, trivial, by rw [← he] at hqK; exact hqK⟩, fun h ↦ hyW (hW'W h)⟩, he⟩

/-- The points of the patches form a fibrewise submanifold. -/
theorem IsPlaced.isFibrewiseSubmanifold [T2Space P] (Q : Fin A.num → Prop) :
    IsFibrewiseSubmanifold n (inclPoint A.coords ⁻¹' A.piece g Q) := by
  rintro ⟨e₀, s₀⟩ hp
  obtain ⟨i, u₀, hQ, hu, he⟩ := (A.inclPoint_mem_piece_iff g Q _).1 hp
  obtain rfl : A.param i (u₀, g s₀) = e₀ := he
  set f : (Fin n → ℝ) × Canon.TopologicalSimplex l → (Fin A.coords → ℝ) × (Fin n → ℝ) :=
    fun y ↦ A.param i (y.1, g y.2)
  set O : Set ((Fin n → ℝ) × Canon.TopologicalSimplex l) := {y | (y.1, g y.2) ∈ A.dom i}
  have hO : IsOpen O := (hA.isOpen i).preimage (by fun_prop)
  have hnear : ∀ O' ∈ 𝓝 (u₀, s₀), ∀ᶠ q in 𝓝 (f (u₀, s₀), s₀),
      q ∈ inclPoint A.coords ⁻¹' A.piece g Q → ∃ v, (v, q.2) ∈ O' ∧ f (v, q.2) = q.1 := by
    intro O' hO'
    have hW : ({z | z.1 = i ∧ z.2 ∈ O'} : Set (A.Index l)) ∈ 𝓝 (i, u₀, s₀) :=
      inter_mem (((isOpen_discrete {i}).preimage continuous_fst).mem_nhds rfl)
        (continuous_snd.continuousAt.preimage_mem_nhds hO')
    filter_upwards [hA.eventually_mem g (x := (i, u₀, s₀)) hu hW] with q hq hqS
    obtain ⟨i', u, -, hu', he'⟩ := (A.inclPoint_mem_piece_iff g Q q).1 hqS
    obtain ⟨hi : i' = i, hmem⟩ := hq (i', u, q.2) hu' (Prod.ext he' rfl)
    subst hi
    exact ⟨u, hmem, he'⟩
  obtain ⟨Φ, L, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_chart_of_parametrisation hO
    (((hA.smooth i).pullback g.continuous).mono fun y hy ↦ hy) (x₀ := (u₀, s₀)) hu
    (hA.injective_deriv hu) (S := inclPoint A.coords ⁻¹' A.piece g Q)
    (fun y hy ↦ (A.inclPoint_mem_piece_iff g Q _).2 ⟨i, y.1, hQ, hy, rfl⟩) hnear
  exact ⟨Φ, L, h₁, h₂.trans (Module.finrank_fin_fun ℝ), h₃, h₄, h₅, h₆⟩

/-- The tangent space at a point of a piece is the image of the derivative of its patch. -/
theorem IsPlaced.verticalTangent_piece [T2Space P] (Q : Fin A.num → Prop) {p : Point n l}
    {i : Fin A.num} {u : Fin n → ℝ} (hQ : Q i) (hu : (u, g p.2) ∈ A.dom i)
    (he : A.point i (u, g p.2) = p.1) :
    verticalTangent (A.piece g Q) p =
      (LinearMap.range (A.deriv i (u, g p.2)).toLinearMap).map
        (inclLinear n A.coords).toLinearMap := by
  set q : ((Fin A.coords → ℝ) × (Fin n → ℝ)) × Canon.TopologicalSimplex l :=
    (A.param i (u, g p.2), p.2)
  have hp : p = inclPoint A.coords q := by
    rw [inclPoint_eq]
    exact Prod.ext he.symm rfl
  conv_lhs => rw [hp]
  rw [verticalTangent_inclPoint fun x hx j hj ↦ A.apply_eq_zero_of_mem_piece g hx j hj]
  have hqS : q ∈ inclPoint A.coords ⁻¹' A.piece g Q :=
    (A.inclPoint_mem_piece_iff g Q q).2 ⟨i, u, hQ, hu, rfl⟩
  set U : Set (Fin n → ℝ) := {x | (x, g p.2) ∈ A.dom i}
  have hU : U ∈ 𝓝 u := ((hA.isOpen i).preimage (Continuous.prodMk_left (g p.2))).mem_nhds hu
  have hmem : LinearMap.range (A.deriv i (u, g p.2)).toLinearMap ≤ Submodule.span ℝ
      (tangentConeAt ℝ {e | (e, q.2) ∈ inclPoint A.coords ⁻¹' A.piece g Q} q.1) := by
    rintro _ ⟨v, rfl⟩
    refine Submodule.subset_span ?_
    have h₁ : v ∈ tangentConeAt ℝ U u := by
      rw [← univ_inter U, tangentConeAt_inter_nhds hU, tangentConeAt_univ]
      trivial
    refine tangentConeAt_mono (image_subset_iff.2 fun x hx ↦ ?_)
      (((hA.smooth i).hasFDerivAt hu).hasFDerivWithinAt.mapsTo_tangent_cone h₁)
    exact (A.inclPoint_mem_piece_iff g Q _).2 ⟨i, x, hQ, hx, rfl⟩
  rw [Submodule.eq_of_le_of_finrank_eq hmem
    (((LinearMap.finrank_range_of_inj (hA.injective_deriv hu)).trans
      (Module.finrank_fin_fun ℝ)).trans
        ((hA.isFibrewiseSubmanifold g Q).finrank_span_tangentConeAt hqS).symm)]

/-- The points of some of the patches form a family of bordisms. -/
theorem IsPlaced.isBordismFamily_piece [T2Space P] (Q : Fin A.num → Prop) :
    IsBordismFamily (D.grid g) (A.piece g Q) := by
  have hmem : ∀ x ∈ A.support g, timeParam (A.pointMap g x) ∈ (D.grid g).box := fun x hx ↦ by
    rw [pointMap_eq]
    exact (D.mem_box_grid g).2 (hA.mem_span hx)
  have hproper : ∀ K, IsCompact K → K ⊆ (D.grid g).box →
      IsCompact (A.piece g Q ∩ timeParam ⁻¹' K) := fun K hK hKbox ↦ by
    have h : A.piece g Q ∩ timeParam ⁻¹' K = A.pointMap g ''
        {x | x ∈ A.support g ∧ Q x.1 ∧ (A.time x.1 (x.2.1, g x.2.2), x.2.2) ∈ K} := by
      ext p
      constructor
      · rintro ⟨⟨x, ⟨hx, hQ⟩, rfl⟩, hp⟩
        rw [mem_preimage, pointMap_eq] at hp
        exact ⟨x, ⟨hx, hQ, hp⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hQ, hp⟩, rfl⟩
        refine ⟨⟨x, ⟨hx, hQ⟩, rfl⟩, ?_⟩
        rw [mem_preimage, pointMap_eq]
        exact hp
    rw [h]
    exact (hA.isCompact_inter_time g Q hK hKbox).image_of_continuousOn fun x hx ↦
      ((continuous_inclPoint _).continuousAt.comp
        (hA.continuousAt_traceMap g hx.1)).continuousWithinAt
  refine
    { mem_box := ?_
      exists_chart := ⟨A.coords, fun p hp j hj ↦ A.apply_eq_zero_of_mem_piece g hp j hj,
        hA.isFibrewiseSubmanifold g Q⟩
      isClosed := fun p hp hbox ↦ ?_
      proper := hproper
      bounded := ?_
      submersive := ?_ }
  · rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
    exact hmem x hx
  · have : CompactSpace (Canon.TopologicalSimplex l) :=
      isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
    obtain ⟨K, hKnhds, hKbox, hK⟩ :=
      local_compact_nhds ((IntervalGrid.isOpen_box (D.grid g)).mem_nhds hbox)
    have hcl : p ∈ closure (A.piece g Q ∩ timeParam ⁻¹' K) :=
      mem_closure_iff_nhds.2 fun t ht ↦ by
        obtain ⟨y, ⟨hy₁, hy₂⟩, hy₃⟩ := mem_closure_iff_nhds.1 hp _
          (inter_mem ht (continuous_timeParam.continuousAt.preimage_mem_nhds hKnhds))
        exact ⟨y, hy₁, hy₃, hy₂⟩
    rw [(hproper K hK hKbox).isClosed.closure_eq] at hcl
    exact hcl.1
  · obtain ⟨C, hC⟩ := Bornology.isBounded_iUnion.2 hA.bounded |>.exists_norm_le
    refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := max C 0)).subset ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨i, u, -, hu, he⟩ := (A.mem_piece_iff g Q p).1 hp
    rw [mem_closedBall_zero_iff]
    show ‖p.1.1 j‖ ≤ _
    rw [← he]
    by_cases hj : j < A.coords
    · have h₁ : ‖(A.param i (u, g p.2)).1‖ ≤ C :=
        hC _ (mem_iUnion.2 ⟨i, (u, g p.2), hu, rfl⟩)
      simpa [point, inclLinear, hj] using
        ((norm_le_pi_norm _ (⟨j, hj⟩ : Fin A.coords)).trans h₁).trans (le_max_left C 0)
    · simp [point, inclLinear, hj]
  · intro p hp r j hrj w
    obtain ⟨i, u, hQ, hu, he⟩ := (A.mem_piece_iff g Q p).1 hp
    rw [hA.verticalTangent_piece g Q hQ hu he]
    have ht : p.1.2 = A.time i (u, g p.2) := by rw [← he]; rfl
    obtain ⟨v, hv⟩ := hA.regular hu r j (ht ▸ hrj) w
    exact ⟨_, Submodule.mem_map_of_mem (LinearMap.mem_range_self _ v), fun r' hr ↦ hv r' hr⟩

variable [T2Space P]

/-- The family of the patches over a simplex of parameters. -/
noncomputable def IsPlaced.family : BordismFamily n m k l where
  intervals := D.grid g
  part β := A.piece g fun i ↦ A.label i = β
  isBordismFamily _ := hA.isBordismFamily_piece g _
  disjoint _ _ hne := Set.disjoint_left.2 fun p hp hp' ↦ by
    obtain ⟨i, u, hi, hu, he⟩ := (A.mem_piece_iff g _ p).1 hp
    obtain ⟨i', u', hi', hu', he'⟩ := (A.mem_piece_iff g _ p).1 hp'
    exact hne (hi.symm.trans ((congrArg A.label (hA.inj hu hu'
      (LeftInverse.injective projLinear_inclLinear (he.trans he'.symm))).1).trans hi'))

/-- The points of the family are those of all patches. -/
theorem IsPlaced.mem_total_family_iff (p : Point n l) :
    p ∈ (hA.family g).total ↔ ∃ i u, (u, g p.2) ∈ A.dom i ∧ A.point i (u, g p.2) = p.1 := by
  simp only [BordismFamily.total, mem_iUnion]
  show (∃ β, p ∈ A.piece g fun i ↦ A.label i = β) ↔ _
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨i, u, hu, he⟩ ↦
    ⟨A.label i, (A.mem_piece_iff g _ p).2 ⟨i, u, rfl, hu, he⟩⟩⟩
  obtain ⟨i, u, -, hu, he⟩ := (A.mem_piece_iff g _ p).1 h
  exact ⟨i, u, hu, he⟩

/-- The points of the family are the piece of all patches. -/
theorem IsPlaced.total_family : (hA.family g).total = A.piece g fun _ ↦ True :=
  Set.ext fun p ↦ (hA.mem_total_family_iff g p).trans <| (by
    simp only [A.mem_piece_iff g _ p, true_and])

/-- The index under a point of the family. -/
noncomputable def IsPlaced.paramOf (p : (hA.family g).total) : A.Index l :=
  let h := (hA.mem_total_family_iff g p).1 p.2
  (h.choose, h.choose_spec.choose, p.1.2)

/-- The index under a point is supported and gives that point. -/
theorem IsPlaced.paramOf_mem (p : (hA.family g).total) :
    hA.paramOf g p ∈ A.support g ∧ A.pointMap g (hA.paramOf g p) = p.1 := by
  obtain ⟨hu, he⟩ := ((hA.mem_total_family_iff g p).1 p.2).choose_spec.choose_spec
  refine ⟨hu, ?_⟩
  rw [pointMap_eq]
  exact Prod.ext he rfl

/-- The index under a point of a patch is the given one. -/
theorem IsPlaced.paramOf_eq (p : (hA.family g).total) {i : Fin A.num} {u : Fin n → ℝ}
    (hu : (u, g p.1.2) ∈ A.dom i) (he : A.point i (u, g p.1.2) = p.1.1) :
    hA.paramOf g p = (i, u, p.1.2) := by
  refine hA.injOn_traceMap g (hA.paramOf_mem g p).1 hu (inclPoint_injective ?_)
  refine (hA.paramOf_mem g p).2.trans ?_
  rw [traceMap, inclPoint_eq]
  exact Prod.ext he.symm rfl

/-- The indices under points depend continuously on them. -/
theorem IsPlaced.continuous_paramOf : Continuous (hA.paramOf g) := by
  refine continuous_iff_continuousAt.2 fun p ↦ tendsto_def.2 fun W hW ↦ ?_
  obtain ⟨hx, hxp⟩ := hA.paramOf_mem g p
  let π : Point n l → ((Fin A.coords → ℝ) × (Fin n → ℝ)) × Canon.TopologicalSimplex l :=
    fun z ↦ (projLinear n A.coords z.1, z.2)
  have hπ : ∀ y, π (A.pointMap g y) = A.traceMap g y := fun y ↦ by
    show π (inclPoint A.coords (A.traceMap g y)) = _
    rw [inclPoint_eq]
    exact Prod.ext (projLinear_inclLinear _) rfl
  have hc : Continuous fun z : (hA.family g).total ↦ π z.1 := by fun_prop
  have hev := hA.eventually_mem g hx hW
  rw [← hπ, hxp] at hev
  filter_upwards [hc.continuousAt.eventually hev] with z hz
  obtain ⟨hz₁, hz₂⟩ := hA.paramOf_mem g z
  exact hz _ hz₁ (by rw [← hπ, hz₂])

section Simplex

variable {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))

/-- The framing of the family of patches: the derivatives applied to the frames of the domains. -/
noncomputable def IsPlaced.framing : Framing (hA.family g).total where
  vec p j :=
    let x := hA.paramOf g p
    inclLinear n A.coords (A.deriv x.1 (x.2.1, g x.2.2) (A.frame x.1 (x.2.1, g x.2.2) j))
  continuous_vec := by
    refine continuous_pi fun j ↦ continuous_iff_continuousAt.2 fun p ↦ ?_
    have h : ContinuousAt (fun x : A.Index a.len ↦ inclLinear n A.coords
        (A.deriv x.1 (x.2.1, g x.2.2) (A.frame x.1 (x.2.1, g x.2.2) j))) (hA.paramOf g p) :=
      (inclLinear n A.coords).continuous.continuousAt.comp <|
        (hA.continuousAt_comp g (F := fun i q ↦ A.deriv i q)
          (fun i ↦ ((hA.smooth i).fibreDeriv (hA.isOpen i)).continuousOn)
          (hA.paramOf_mem g p).1).clm_apply
        (hA.continuousAt_comp g (F := fun i q ↦ A.frame i q j)
          (fun i ↦ (continuous_apply j).comp_continuousOn (hA.continuousOn_frame i))
          (hA.paramOf_mem g p).1)
    exact h.comp (hA.continuous_paramOf g).continuousAt
  linearIndependent p := by
    have hu := (hA.paramOf_mem g p).1
    refine LinearIndependent.map' (f := (inclLinear n A.coords).toLinearMap.comp
      (A.deriv _ _).toLinearMap) (hA.frame_indep hu) (LinearMap.ker_eq_bot.2 ?_)
    exact (LeftInverse.injective projLinear_inclLinear).comp (hA.injective_deriv hu)
  span_eq p := by
    obtain ⟨i, u, hu, he⟩ := (hA.mem_total_family_iff g p.1).1 p.2
    have htan : verticalTangent (hA.family g).total p.1 =
        (LinearMap.range (A.deriv i (u, g p.1.2)).toLinearMap).map
          (inclLinear n A.coords).toLinearMap := by
      refine (congrArg (fun M ↦ verticalTangent M p.1) (hA.total_family g)).trans ?_
      exact hA.verticalTangent_piece g _ trivial hu he
    rw [htan, hA.paramOf_eq g p hu he, ← LinearMap.range_comp, LinearMap.range_eq_map,
      ← (hA.frame_indep (i := i) (q := (u, g p.1.2)) hu).span_eq_top_of_card_eq_finrank'
        (by simp), Submodule.map_span, ← range_comp]
    rfl

/-- The framing at a point of a patch. -/
theorem IsPlaced.vec_framing (p : (hA.family g).total) {i : Fin A.num} {u : Fin n → ℝ}
    (hu : (u, g p.1.2) ∈ A.dom i) (he : A.point i (u, g p.1.2) = p.1.1) (j : Fin n) :
    (hA.framing g).vec p j =
      inclLinear n A.coords (A.deriv i (u, g p.1.2) (A.frame i (u, g p.1.2) j)) := by
  change (fun x : A.Index a.len ↦
      inclLinear n A.coords (A.deriv x.1 (x.2.1, g x.2.2) (A.frame x.1 (x.2.1, g x.2.2) j)))
    (hA.paramOf g p) = _
  rw [hA.paramOf_eq g p hu he]

end Simplex

end Patches

end CobordismLow
