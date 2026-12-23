import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory
import Canon.Lemmas.OpenClosedTFT.AnnulusSurfaces
import Canon.Lemmas.Skein.BoundarySegment
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.ProdMap

/-!
Enumerated open-closed surfaces on the closed annulus `circle × [0, 1]`, for the tests of
open-closed topological field theories.

* The strings of `OpenClosedAnnulus.twoCircles ε l` and of `OpenClosedAnnulus.openStrings a b c ε`
  with their directions and sectors, and enumerations of them.
* `OpenClosedAnnulus.isSewing_cylinder`: a cylinder sewn onto a cylinder is a cylinder.
-/

open Set Surface.CutExamples TensorProduct
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedAnnulus

open OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory Skein Skein.HalfPlaneBoundary

variable {L : Type}

/-! ### The two boundary circles -/

/-- The circle `k` of `twoCircles ε l` is a string exactly when it has no label; it is then a
closed string, incoming when its mark is `true` and outgoing when its mark is `false`. -/
theorem isString_twoCircles_iff (ε : Fin 2 → Bool) (l : Fin 2 → Option L) (e : Bool)
    (s : Option (L × L)) (k : Fin 2) :
    IsString (twoCircles ε l) e s k ↔ l k = none ∧ ε k = e ∧ s = none := by
  constructor
  · rintro ⟨hl, hd, hs⟩
    refine ⟨hl, hd, ?_⟩
    cases s with
    | none => rfl
    | some ab =>
      obtain ⟨a, b⟩ := ab
      obtain ⟨-, I, x, y, hp, -⟩ := hs
      have h2 := congrArg Prod.snd hp
      exact absurd h2 (by simp [twoCircles, circlePiece])
  · rintro ⟨hl, hd, rfl⟩
    exact ⟨hl, hd, rfl⟩

/-- An enumeration of the closed strings of `twoCircles ε l`. -/
theorem isEnumeration_twoCircles (ε : Fin 2 → Bool) (l : Fin 2 → Option L) {m n : ℕ}
    (inc : Fin m → Fin 2) (out : Fin n → Fin 2) (hinc : Function.Injective inc)
    (hout : Function.Injective out) (h1 : ∀ i, l (inc i) = none ∧ ε (inc i) = true)
    (h2 : ∀ j, l (out j) = none ∧ ε (out j) = false)
    (h3 : ∀ k, l k = none → ε k = true → k ∈ range inc)
    (h4 : ∀ k, l k = none → ε k = false → k ∈ range out) :
    IsEnumeration (twoCircles ε l) (fun _ => none) (fun _ => none) inc out :=
  ⟨hinc, hout, fun i => (isString_twoCircles_iff ε l true none (inc i)).2
      ⟨(h1 i).1, (h1 i).2, rfl⟩,
    fun j => (isString_twoCircles_iff ε l false none (out j)).2 ⟨(h2 j).1, (h2 j).2, rfl⟩,
    fun k s hk => by
      obtain ⟨a, b, -⟩ := (isString_twoCircles_iff ε l true s k).1 hk
      exact h3 k a b,
    fun k s hk => by
      obtain ⟨a, b, -⟩ := (isString_twoCircles_iff ε l false s k).1 hk
      exact h4 k a b⟩

/-- The cylinder: the lower circle is an incoming closed string and the upper circle an
outgoing one. -/
theorem isEnumeration_cylinder :
    IsEnumeration (twoCircles (L := L) ![true, false] ![none, none]) (fun _ : Fin 1 => none)
      (fun _ : Fin 1 => none) (![0] : Fin 1 → Fin 2) (![1] : Fin 1 → Fin 2) := by
  refine isEnumeration_twoCircles _ _ _ _ (Function.injective_of_subsingleton _)
    (Function.injective_of_subsingleton _) ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    exact ⟨rfl, rfl⟩
  · intro j
    fin_cases j
    exact ⟨rfl, rfl⟩
  · intro k _ hk
    fin_cases k
    · exact ⟨0, rfl⟩
    · exact absurd hk (by simp)
  · intro k _ hk
    fin_cases k
    · exact absurd hk (by simp)
    · exact ⟨0, rfl⟩

/-- The annulus with two incoming closed strings and no outgoing string. -/
theorem isEnumeration_twoIncoming :
    IsEnumeration (twoCircles (L := L) ![true, true] ![none, none]) (fun _ : Fin 2 => none)
      (fun _ : Fin 0 => none) (![0, 1] : Fin 2 → Fin 2) (Fin.elim0 : Fin 0 → Fin 2) := by
  refine isEnumeration_twoCircles _ _ _ _ ?_ (Function.injective_of_subsingleton _) ?_ ?_ ?_ ?_
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  · intro i
    fin_cases i <;> exact ⟨rfl, rfl⟩
  · intro j
    exact j.elim0
  · intro k _ _
    fin_cases k
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · intro k _ hk
    fin_cases k <;> exact absurd hk (by simp)

/-! ### Segments of the lower circle -/

/-- A short segment of the circle `circle × {0}`, read from its smaller angle to its larger one,
runs along the boundary in the direction of the boundary orientation. -/
theorem hasDirection_annulusEdge {t₀ t₁ : ℝ} (h : t₀ < t₁) (h1 : t₁ ≤ t₀ + 1) :
    HasDirection annulusOrientation true
      (annulusEdge t₀ t₁, Sum.inr (annulusPt t₀, annulusPt t₁)) := by
  obtain ⟨ψ, hψ, hp⟩ := exists_isOrientedHalfDisc_annulusEdgeParam h h1
  refine ⟨ψ, hψ, ?_, ?_, ?_⟩
  · rw [← range_annulusEdgeParam h]
    exact congrArg range (funext fun t => (hp t).symm)
  · have h0 := hp 0
    have e : ((0 : unitInterval) : ℝ) = 0 := rfl
    simp only [annulusEdgeParam, e, zero_mul, add_zero, neg_zero] at h0
    exact h0.symm
  · have h0 := hp 1
    have e : ((1 : unitInterval) : ℝ) = 1 := rfl
    simp only [annulusEdgeParam, e, one_mul, add_sub_cancel] at h0
    exact h0.symm

/-- A short segment of the circle `circle × {0}`, read from its larger angle to its smaller one,
runs along the boundary against the boundary orientation. -/
theorem hasDirection_annulusEdge_rev {t₀ t₁ : ℝ} (h : t₀ < t₁) (h1 : t₁ ≤ t₀ + 1) :
    HasDirection annulusOrientation false
      (annulusEdge t₀ t₁, Sum.inr (annulusPt t₁, annulusPt t₀)) := by
  obtain ⟨ψ, hψ, hr, h0, h1⟩ := hasDirection_annulusEdge h h1
  exact ⟨ψ, hψ, hr, h0, h1⟩

/-! ### The lower circle cut into four segments -/

/-- The piece `0` of `openStrings a b c ε` is an open string boundary from the curve labelled
`b` to the curve labelled `a`. -/
theorem isOpenStringBoundary_openStrings_zero (a b : L) (c : Option L) (ε : Bool) :
    (openStrings a b c ε).IsOpenStringBoundary (0 : Fin 5) b a :=
  ⟨rfl, _, _, _, rfl,
    ⟨(3 : Fin 5), annulusPt_two_pi ▸ right_mem_annulusEdge three_lt_two_pi.le, rfl⟩,
    (1 : Fin 5), left_mem_annulusEdge (by norm_num), rfl⟩

/-- The piece `2` of `openStrings a b c ε` is an open string boundary from the curve labelled
`b` to the curve labelled `a`. -/
theorem isOpenStringBoundary_openStrings_two (a b : L) (c : Option L) (ε : Bool) :
    (openStrings a b c ε).IsOpenStringBoundary (2 : Fin 5) b a :=
  ⟨rfl, _, _, _, rfl, ⟨(3 : Fin 5), left_mem_annulusEdge three_lt_two_pi.le, rfl⟩,
    (1 : Fin 5), right_mem_annulusEdge (by norm_num), rfl⟩

/-- The piece `0` of `openStrings a b c ε` is an incoming open string with the sector
`(b, a)`. -/
theorem isString_openStrings_zero (a b : L) (c : Option L) (ε : Bool) :
    IsString (openStrings a b c ε) true (some (b, a)) (0 : Fin 5) :=
  ⟨rfl, hasDirection_annulusEdge (by norm_num) (by norm_num),
    isOpenStringBoundary_openStrings_zero a b c ε⟩

/-- The piece `2` of `openStrings a b c ε` is an outgoing open string with the sector
`(b, a)`. -/
theorem isString_openStrings_two (a b : L) (c : Option L) (ε : Bool) :
    IsString (openStrings a b c ε) false (some (b, a)) (2 : Fin 5) :=
  ⟨rfl, hasDirection_annulusEdge_rev (by norm_num) (by norm_num),
    isOpenStringBoundary_openStrings_two a b c ε⟩

/-! ### The two halves of the annulus -/

/-- The identity map from the product `circle × [0, 1]` onto the annulus. -/
abbrev toAnnulus : Circle × Icc (0 : ℝ) 1 ≃ Annulus :=
  Manifold.ModelChange.equiv _ (Circle × Set.Icc (0 : ℝ) 1) _

/-- The map `(z, t) ↦ (z, a + t / 2)` of the product `circle × [0, 1]`. -/
def halfCore (a : ℝ) (p : Circle × Icc (0 : ℝ) 1) : Circle × Icc (0 : ℝ) 1 :=
  (p.1, projIcc 0 1 zero_le_one (a + (p.2 : ℝ) / 2))

/-- The map `(z, t) ↦ (z, a + t / 2)` of the annulus: for `a = 0` it carries the annulus onto
its lower half `circle × [0, 1/2]`, and for `a = 1/2` onto its upper half `circle × [1/2, 1]`. -/
def half (a : ℝ) (x : Annulus) : Annulus :=
  toAnnulus (halfCore a (toAnnulus.symm x))

theorem half_toAnnulus (a : ℝ) (p : Circle × Icc (0 : ℝ) 1) :
    half a (toAnnulus p) = toAnnulus (halfCore a p) := by
  unfold half
  rw [Equiv.symm_apply_apply]

theorem halfCore_snd_coe {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (p : Circle × Icc (0 : ℝ) 1) :
    ((halfCore a p).2 : ℝ) = a + (p.2 : ℝ) / 2 :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one
    ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)

theorem annulusHeight_half {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (x : Annulus) :
    annulusHeight (half a x) = a + annulusHeight x / 2 := by
  obtain ⟨p, rfl⟩ := toAnnulus.surjective x
  rw [half_toAnnulus, annulusHeight_equiv, annulusHeight_equiv, halfCore_snd_coe ha ha']

theorem continuous_half (a : ℝ) : Continuous (half a) := by
  have h1 : Continuous (halfCore a) :=
    continuous_fst.prodMk (continuous_projIcc.comp
      (continuous_const.add ((continuous_subtype_val.comp continuous_snd).div_const 2)))
  exact (Manifold.ModelChange.homeomorph _ (Circle × Set.Icc (0 : ℝ) 1) _).continuous.comp
    (h1.comp (Manifold.ModelChange.homeomorph _ (Circle × Set.Icc (0 : ℝ) 1) _).symm.continuous)

theorem injective_half {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) : Function.Injective (half a) := by
  intro x y h
  obtain ⟨p, rfl⟩ := toAnnulus.surjective x
  obtain ⟨q, rfl⟩ := toAnnulus.surjective y
  rw [half_toAnnulus, half_toAnnulus] at h
  have hc := toAnnulus.injective h
  have h1 : p.1 = q.1 := by
    have h0 := congrArg Prod.fst hc
    exact h0
  have h2 : ((halfCore a p).2 : ℝ) = (halfCore a q).2 := by rw [hc]
  rw [halfCore_snd_coe ha ha', halfCore_snd_coe ha ha'] at h2
  have h3 : p.2 = q.2 := Subtype.ext (by linarith)
  exact congrArg toAnnulus (Prod.ext h1 h3)

/-- The image of the map `(z, t) ↦ (z, a + t / 2)`: the points of height between `a` and
`a + 1/2`. -/
theorem range_half {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    range (half a) = {x | a ≤ annulusHeight x ∧ annulusHeight x ≤ a + 1 / 2} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨p, rfl⟩ := toAnnulus.surjective y
    change a ≤ annulusHeight (half a (toAnnulus p)) ∧ annulusHeight (half a (toAnnulus p)) ≤ _
    rw [annulusHeight_half ha ha', annulusHeight_equiv]
    exact ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨p, rfl⟩ := toAnnulus.surjective x
    rw [annulusHeight_equiv] at h1 h2
    refine ⟨toAnnulus (p.1, ⟨2 * ((p.2 : ℝ) - a), by linarith, by linarith⟩), ?_⟩
    rw [half_toAnnulus]
    refine congrArg toAnnulus (Prod.ext rfl (Subtype.ext ?_))
    rw [halfCore_snd_coe ha ha']
    change a + 2 * ((p.2 : ℝ) - a) / 2 = p.2
    ring

/-- The image of a circle of height `s` under the map `(z, t) ↦ (z, a + t / 2)`: the circle of
height `a + s / 2`. -/
theorem image_half_height {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    half a '' {x | annulusHeight x = s} = {x | annulusHeight x = a + s / 2} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change annulusHeight y = s at hy
    change annulusHeight (half a y) = a + s / 2
    rw [annulusHeight_half ha ha', hy]
  · intro hx
    change annulusHeight x = a + s / 2 at hx
    have hr : x ∈ range (half a) := by
      rw [range_half ha ha']
      exact ⟨by rw [hx]; linarith [hs.1], by rw [hx]; linarith [hs.2]⟩
    obtain ⟨y, rfl⟩ := hr
    refine ⟨y, ?_, rfl⟩
    rw [annulusHeight_half ha ha'] at hx
    change annulusHeight y = s
    linarith

theorem range_annulusPt_eq : range annulusPt = {x | annulusHeight x = 0} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact annulusHeight_annulusPt t
  · intro hx
    obtain ⟨t, rfl⟩ := exists_eq_annulusPt hx
    exact mem_range_self t

theorem range_annulusTopPt_eq : range annulusTopPt = {x | annulusHeight x = 1} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact annulusHeight_annulusTopPt t
  · intro hx
    obtain ⟨t, rfl⟩ := exists_eq_annulusTopPt hx
    exact mem_range_self t

/-- The map `(z, t) ↦ (z, a + t / 2)` of the product `circle × [0, 1]` preserves the product
orientation at the points with `0 < t < 1`. -/
theorem preservesAt_halfCore {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) {p : Circle × Icc (0 : ℝ) 1}
    (h0 : 0 < (p.2 : ℝ)) (h1 : (p.2 : ℝ) < 1) :
    (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).PreservesAt
        (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)) (halfCore a) p ∧
      MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) (halfCore a) p := by
  have hg : HasDerivAt (fun t : ℝ => a + t / 2) (1 / 2) (p.2 : ℝ) := by
    simpa using ((hasDerivAt_id (p.2 : ℝ)).div_const 2).const_add a
  have hlo : 0 < a + (p.2 : ℝ) / 2 := by linarith
  have hhi : a + (p.2 : ℝ) / 2 < 1 := by linarith
  have d1 : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) p.2 :=
    (contMDiff_subtypeVal_Icc (n := 1) _).mdifferentiableAt one_ne_zero
  have d2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => a + t / 2) (p.2 : ℝ) :=
    hg.differentiableAt.mdifferentiableAt
  have d3 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one)
      (a + (p.2 : ℝ) / 2) :=
    ((contMDiffOn_projIcc (a + (p.2 : ℝ) / 2) ⟨hlo.le, hhi.le⟩).contMDiffAt
      (Icc_mem_nhds hlo hhi)).mdifferentiableAt one_ne_zero
  have e1 : (Manifold.Orientation.icc 0 1).PreservesAt Manifold.lineOrientation
      (Subtype.val : Icc (0 : ℝ) 1 → ℝ) p.2 :=
    Manifold.Orientation.preservesAt_subtypeVal_icc h1
  have e2 : Manifold.lineOrientation.PreservesAt Manifold.lineOrientation
      (fun t : ℝ => a + t / 2) (p.2 : ℝ) :=
    Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hg (by norm_num) _
  have e3 : Manifold.lineOrientation.PreservesAt (Manifold.Orientation.icc 0 1)
      (projIcc (0 : ℝ) 1 zero_le_one) (a + (p.2 : ℝ) / 2) :=
    Manifold.Orientation.preservesAt_projIcc hlo hhi
  have e12 := Manifold.Orientation.PreservesAt.comp (f := (Subtype.val : Icc (0 : ℝ) 1 → ℝ))
    (g := fun t : ℝ => a + t / 2) e2 e1 d2 d1
  have d12 : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ)
      ((fun t : ℝ => a + t / 2) ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) p.2 :=
    MDifferentiableAt.comp (f := (Subtype.val : Icc (0 : ℝ) 1 → ℝ))
      (g := fun t : ℝ => a + t / 2) p.2 d2 d1
  have e123 := Manifold.Orientation.PreservesAt.comp
    (f := (fun t : ℝ => a + t / 2) ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ))
    (g := projIcc (0 : ℝ) 1 zero_le_one) e3 e12 d3 d12
  have d123 : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one ∘
      (fun t : ℝ => a + t / 2) ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) p.2 :=
    MDifferentiableAt.comp (f := (fun t : ℝ => a + t / 2) ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ))
      (g := projIcc (0 : ℝ) 1 zero_le_one) p.2 d3 d12
  exact ⟨Manifold.Orientation.PreservesAt.prodMap (p := p)
    (Surface.circleOrientation.preservesAt_id p.1) e123 mdifferentiableAt_id d123,
    mdifferentiableAt_id.prodMap d123⟩

/-- The map `(z, t) ↦ (z, a + t / 2)` of the annulus preserves the orientation at the points
off the boundary. -/
theorem preservesAt_half {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) {x : Annulus}
    (hx : x ∉ (𝓡∂ 2).boundary Annulus) :
    annulusOrientation.PreservesAt annulusOrientation (half a) x := by
  obtain ⟨p, rfl⟩ := toAnnulus.surjective x
  have hb : p.2 ≠ ⊥ ∧ p.2 ≠ ⊤ := by
    rw [Manifold.EuclideanProdOverHalfSpace.boundary_eq,
      ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc] at hx
    exact ⟨fun h => hx ⟨p, ⟨mem_univ _, Or.inl h⟩, rfl⟩,
      fun h => hx ⟨p, ⟨mem_univ _, Or.inr h⟩, rfl⟩⟩
  have h0 : 0 < (p.2 : ℝ) := lt_of_le_of_ne p.2.2.1 fun h => hb.1 (Subtype.ext h.symm)
  have h1 : (p.2 : ℝ) < 1 := lt_of_le_of_ne p.2.2.2 fun h => hb.2 (Subtype.ext h)
  obtain ⟨hc, hd⟩ := preservesAt_halfCore ha ha' h0 h1
  have hsymm : MDifferentiableAt (𝓡∂ 2) ((𝓡 1).prod (𝓡∂ 1))
      (toAnnulus.symm : Annulus → Circle × Icc (0 : ℝ) 1) (toAnnulus p) :=
    (Manifold.EuclideanProdOverHalfSpace.diffeomorph annulusCoords annulusCoords_inr
      (Circle × Icc (0 : ℝ) 1) 1).symm.mdifferentiable one_ne_zero _
  have hcd : MDifferentiableAt (𝓡∂ 2) ((𝓡 1).prod (𝓡∂ 1))
      (fun y : Annulus => halfCore a (toAnnulus.symm y)) (toAnnulus p) :=
    MDifferentiableAt.comp (toAnnulus p) (g := halfCore a)
      (f := (toAnnulus.symm : Annulus → Circle × Icc (0 : ℝ) 1)) hd hsymm
  refine (Manifold.ModelChange.preservesAt_equiv_comp_iff _ _ hcd).2 ?_
  exact (Manifold.ModelChange.preservesAt_comp_equiv_symm_iff _ _ hd).2 hc

theorem annulusHeight_mem (x : Annulus) : annulusHeight x ∈ Icc (0 : ℝ) 1 :=
  (toAnnulus.symm x).2.2

/-- The lower circle is carried onto itself by the map `(z, t) ↦ (z, t / 2)`. -/
theorem image_half_zero_annulusPt : half 0 '' range annulusPt = range annulusPt := by
  rw [range_annulusPt_eq, image_half_height le_rfl (by norm_num) ⟨le_rfl, zero_le_one⟩]
  norm_num

/-- The upper circle is carried onto itself by the map `(z, t) ↦ (z, 1/2 + t / 2)`. -/
theorem image_half_half_annulusTopPt : half (1 / 2) '' range annulusTopPt = range annulusTopPt := by
  rw [range_annulusTopPt_eq, image_half_height (by norm_num) le_rfl ⟨zero_le_one, le_rfl⟩]
  norm_num

/-- The upper circle goes to the middle circle under the map `(z, t) ↦ (z, t / 2)`. -/
theorem image_half_zero_annulusTopPt :
    half 0 '' range annulusTopPt = {x | annulusHeight x = 1 / 2} := by
  rw [range_annulusTopPt_eq, image_half_height le_rfl (by norm_num) ⟨zero_le_one, le_rfl⟩]
  norm_num

/-- The lower circle goes to the middle circle under the map `(z, t) ↦ (z, 1/2 + t / 2)`. -/
theorem image_half_half_annulusPt :
    half (1 / 2) '' range annulusPt = {x | annulusHeight x = 1 / 2} := by
  rw [range_annulusPt_eq, image_half_height (by norm_num) le_rfl ⟨le_rfl, zero_le_one⟩]
  norm_num

/-- **Two cylinders sewn along a closed string boundary give a cylinder.**  The first cylinder
is the lower half of the annulus and the second one its upper half; the outgoing circle of the
first and the incoming circle of the second are the middle circle. -/
theorem isSewing_cylinder :
    IsSewing (twoCircles (L := L) ![true, false] ![none, none])
      (twoCircles (L := L) ![true, false] ![none, none])
      (twoCircles (L := L) ![true, false] ![none, none])
      (![0] : Fin 1 → Fin 2) (![1] : Fin 1 → Fin 2) (![0] : Fin 1 → Fin 2)
      (![1] : Fin 1 → Fin 2) (![0] : Fin 1 → Fin 2) (![1] : Fin 1 → Fin 2) := by
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have e1 : range (half 0) = {x | 0 ≤ annulusHeight x ∧ annulusHeight x ≤ 0 + 1 / 2} :=
    range_half le_rfl hh
  have e2 : range (half (1 / 2)) =
      {x | 1 / 2 ≤ annulusHeight x ∧ annulusHeight x ≤ 1 / 2 + 1 / 2} := range_half hh le_rfl
  refine ⟨half 0, half (1 / 2), continuous_half 0, injective_half le_rfl hh,
    continuous_half _, injective_half hh le_rfl, fun x hx => preservesAt_half le_rfl hh hx,
    fun x hx => preservesAt_half hh le_rfl hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    have hx := annulusHeight_mem x
    rcases le_total (annulusHeight x) (1 / 2) with h | h
    · exact Or.inl ((Set.ext_iff.1 e1 x).2 ⟨hx.1, by linarith⟩)
    · exact Or.inr ((Set.ext_iff.1 e2 x).2 ⟨h, by linarith [hx.2]⟩)
  · ext x
    constructor
    · rintro ⟨h1, h2⟩
      have h1' := ((Set.ext_iff.1 e1 x).1 h1).2
      have h2' := ((Set.ext_iff.1 e2 x).1 h2).1
      refine mem_iUnion.2 ⟨0, (Set.ext_iff.1 image_half_zero_annulusTopPt x).2 ?_⟩
      change annulusHeight x = 1 / 2
      linarith
    · intro hx
      obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      fin_cases k
      have hk' : annulusHeight x = 1 / 2 := (Set.ext_iff.1 image_half_zero_annulusTopPt x).1 hk
      exact ⟨(Set.ext_iff.1 e1 x).2 ⟨by linarith, by linarith⟩,
        (Set.ext_iff.1 e2 x).2 ⟨by linarith, by linarith⟩⟩
  · intro k
    fin_cases k
    refine ⟨?_, fun _ _ _ _ _ _ h => ?_⟩
    · change half 0 '' range annulusTopPt = half (1 / 2) '' range annulusPt
      rw [image_half_zero_annulusTopPt, image_half_half_annulusPt]
    · exact absurd (congrArg Prod.snd h) (by simp [twoCircles, circlePiece])
  · intro i
    fin_cases i
    change (range annulusPt, Sum.inl true) = (half 0 '' range annulusPt, Sum.inl true)
    rw [image_half_zero_annulusPt]
  · intro l
    fin_cases l
    change (range annulusTopPt, Sum.inl false) = (half (1 / 2) '' range annulusTopPt, Sum.inl false)
    rw [image_half_half_annulusTopPt]
  · intro i c h
    fin_cases i <;> exact absurd h (by simp [twoCircles])
  · intro i c h
    fin_cases i <;> exact absurd h (by simp [twoCircles])

end OpenClosedAnnulus

end
