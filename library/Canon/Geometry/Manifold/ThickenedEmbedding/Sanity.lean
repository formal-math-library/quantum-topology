import Canon.Geometry.Manifold.ThickenedEmbedding
import Canon.Lemmas.Manifold.HalfPlaneCollar
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Tests for the thickened embeddings of a 1-manifold in the boundary of a surface

* Smooth embeddings of a subset: on the whole manifold they are the smooth maps with injective
  differentials that are topological embeddings, and the smooth embeddings of Mathlib when the
  manifolds have no boundary; the cube of the line is not one.
* The collar interval contains `[0, 1]` and the end that goes to the boundary; the interval on
  the left is the mirror image of the interval on the right.
* Properties: the end of the collar is a smooth embedding of the 1-manifold; the image of
  `push` misses the part `C × [0, 1]` of the collar; `push` and the isotopy are injective, fix
  the points outside the collar and carry the collar into itself; only the values of the
  collar on the collar and of the isotopy on `[0, 1]` matter.
* Examples: a thickened right embedding and a thickened left embedding of the line in the
  boundary of the closed half-plane, with their values.
* A value: with the standard collar of the half-plane on the right, `push` sends every point
  strictly beyond the line at height `1`.
* Non-examples: `push` is never the identity when the 1-manifold is not empty, a thickened
  embedding of the empty 1-manifold is trivial, and a surface without boundary points admits
  no thickened embedding of a nonempty 1-manifold.
-/

namespace Manifold

open Set Function Topology
open scoped ContDiff Manifold

/-! ### Smooth embeddings of a subset -/

section IsEmbeddingOn

variable {E E' H H' M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {f g : M → M'} {s : Set M}

/-- On the whole manifold, a smooth embedding is a smooth map with injective differentials that
is a topological embedding. -/
theorem isEmbeddingOn_univ_iff :
    IsEmbeddingOn I I' f univ ↔
      ContMDiff I I' ∞ f ∧ (∀ x, Injective (mfderiv I I' f x)) ∧ IsEmbedding f := by
  have e : IsEmbedding ((univ : Set M).domRestrict f) ↔ IsEmbedding f :=
    ⟨fun h => h.comp (Homeomorph.Set.univ M).symm.isEmbedding,
      fun h => h.comp IsEmbedding.subtypeVal⟩
  rw [IsEmbeddingOn, contMDiffOn_univ, mfderivWithin_univ, e]
  simp

/-- For manifolds without boundary modelled on finite-dimensional spaces, the smooth embeddings
of the whole manifold are the smooth embeddings of Mathlib. -/
theorem isEmbeddingOn_univ_iff_isSmoothEmbedding {E E' M M' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace M']
    [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ M'] {f : M → M'} :
    IsEmbeddingOn 𝓘(ℝ, E) 𝓘(ℝ, E') f univ ↔ IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := by
  rw [isEmbeddingOn_univ_iff, isSmoothEmbedding_iff,
    isImmersion_iff_injective_mfderiv (by simp), and_assoc]

/-- The identity is a smooth embedding of the whole manifold. -/
theorem isEmbeddingOn_id : IsEmbeddingOn I I (id : M → M) univ :=
  isEmbeddingOn_univ_iff.2 ⟨contMDiff_id, fun x => by
    rw [mfderiv_id]
    exact injective_id, IsEmbedding.id⟩

/-- A smooth embedding of a subset is injective on it. -/
theorem IsEmbeddingOn.injOn (h : IsEmbeddingOn I I' f s) : InjOn f s :=
  injOn_iff_injective.2 h.2.2.injective

/-- A smooth embedding of a subset is continuous on it. -/
theorem IsEmbeddingOn.continuousOn (h : IsEmbeddingOn I I' f s) : ContinuousOn f s :=
  h.1.continuousOn

/-- Being a smooth embedding of a subset depends only on the values of the map on the
subset. -/
theorem IsEmbeddingOn.congr (h : IsEmbeddingOn I I' f s) (hg : ∀ x ∈ s, g x = f x) :
    IsEmbeddingOn I I' g s := by
  refine ⟨h.1.congr hg, fun x hx => ?_, ?_⟩
  · rw [mfderivWithin_congr hg (hg x hx)]
    exact h.2.1 x hx
  · have e : s.domRestrict g = s.domRestrict f := funext fun x => hg x x.2
    rw [e]
    exact h.2.2

/-- The cube `x ↦ x ^ 3` is not a smooth embedding of the line: its differential vanishes at
`0`. -/
theorem not_isEmbeddingOn_cube :
    ¬ IsEmbeddingOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 3) univ := by
  intro h
  have h0 := (isEmbeddingOn_univ_iff.1 h).2.1 0
  have hd : HasFDerivAt (fun x : ℝ => x ^ 3) (0 : ℝ →L[ℝ] ℝ) 0 := by
    simpa using (hasDerivAt_pow 3 (0 : ℝ)).hasFDerivAt
  rw [mfderiv_eq_fderiv, hd.fderiv] at h0
  have h1 : Injective (⇑(0 : ℝ →L[ℝ] ℝ)) := h0
  exact one_ne_zero (h1 (a₁ := 1) (a₂ := 0) rfl)

end IsEmbeddingOn

/-! ### The collar interval -/

/-- The end of the collar interval that is sent to the boundary belongs to the interval. -/
theorem collarEnd_mem_collarInterval (right : Bool) {ε : ℝ} (hε : 0 < ε) :
    collarEnd right ∈ collarInterval right ε := by
  cases right
  · show (0 : ℝ) ∈ Ico (0 : ℝ) (1 + ε)
    exact ⟨le_rfl, by linarith⟩
  · show (1 : ℝ) ∈ Ioc (-ε) 1
    exact ⟨by linarith, le_rfl⟩

/-- The interval `[0, 1]`, over which the collar is the `Φ` of the source, lies in the collar
interval. -/
theorem Icc_subset_collarInterval (right : Bool) {ε : ℝ} (hε : 0 < ε) :
    Icc (0 : ℝ) 1 ⊆ collarInterval right ε := by
  intro s hs
  cases right
  · exact ⟨hs.1, by linarith [hs.2]⟩
  · exact ⟨by linarith [hs.1], hs.2⟩

/-- The collar interval on the left is the mirror image of the collar interval on the right
under `s ↦ 1 - s`, which exchanges the two ends. -/
theorem collarInterval_false_eq_image (ε : ℝ) :
    collarInterval false ε = (fun s => 1 - s) '' collarInterval true ε := by
  ext s
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨1 - s, ⟨by linarith, by linarith⟩, by ring⟩
  · rintro ⟨u, ⟨h0, h1⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩

/-- The end sent to the boundary is `1` on the right and `0` on the left; the mirror
`s ↦ 1 - s` exchanges the two. -/
theorem collarEnd_eq : collarEnd true = 1 ∧ collarEnd false = 1 - collarEnd true :=
  ⟨rfl, by simp [collarEnd]⟩

/-- On the right the collar interval reaches below `0` by less than its width and stops at
`1`; on the left it starts at `0` and reaches beyond `1` by less than its width. -/
theorem mem_collarInterval_of_width {ε : ℝ} (hε : 0 < ε) :
    -ε / 2 ∈ collarInterval true ε ∧ -ε ∉ collarInterval true ε ∧
      1 + ε / 2 ∉ collarInterval true ε ∧ 1 + ε / 2 ∈ collarInterval false ε ∧
      1 + ε ∉ collarInterval false ε ∧ -ε / 2 ∉ collarInterval false ε := by
  refine ⟨⟨by linarith, by linarith⟩, fun h => lt_irrefl _ h.1, fun h => ?_,
    ⟨by linarith, by linarith⟩, fun h => lt_irrefl _ h.2, fun h => ?_⟩
  · have := h.2
    linarith
  · have := h.1
    linarith

/-! ### Properties of thickened embeddings -/

namespace ThickenedEmbedding

variable {right : Bool} {C : Type*} [TopologicalSpace C]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C] [IsManifold (𝓡 1) ∞ C] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (Θ : ThickenedEmbedding right C M)

/-- The restriction of the collar to its end, the `ξ` of the source, is a smooth embedding of
the 1-manifold into the surface; by `collar_mem_boundary` its image lies in the boundary. -/
theorem isEmbeddingOn_collarEnd :
    IsEmbeddingOn (𝓡 1) (𝓡∂ 2) (fun c => Θ.collar (c, collarEnd right)) univ := by
  have hmem : ∀ c : C, (c, collarEnd right) ∈ (univ : Set C) ×ˢ collarInterval right Θ.ε :=
    fun c => ⟨mem_univ _, collarEnd_mem_collarInterval right Θ.ε_pos⟩
  have hι : ContMDiff (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (fun c : C => (c, collarEnd right)) :=
    contMDiff_id.prodMk contMDiff_const
  refine isEmbeddingOn_univ_iff.2 ⟨Θ.isEmbeddingOn_collar.1.comp_contMDiff hι hmem,
    fun c => ?_, ?_⟩
  · have hd : HasMFDerivAt (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (fun c : C => (c, collarEnd right)) c
        ((ContinuousLinearMap.id ℝ (TangentSpace (𝓡 1) c)).prod
          (0 : TangentSpace (𝓡 1) c →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (collarEnd right))) :=
      (hasMFDerivAt_id c).prodMk (hasMFDerivAt_const (collarEnd right) c)
    have hΞ := ((Θ.isEmbeddingOn_collar.1 _ (hmem c)).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt
    have hc := (HasMFDerivWithinAt.comp c hΞ hd.hasMFDerivWithinAt
      (s := univ) fun x _ => hmem x)
    rw [hasMFDerivWithinAt_univ] at hc
    have e : mfderiv (𝓡 1) (𝓡∂ 2) (fun c => Θ.collar (c, collarEnd right)) c = _ := hc.mfderiv
    rw [e]
    refine (Θ.isEmbeddingOn_collar.2.1 _ (hmem c)).comp fun v w hvw => ?_
    exact congrArg Prod.fst hvw
  · have e : (fun c => Θ.collar (c, collarEnd right)) =
        ((univ : Set C) ×ˢ collarInterval right Θ.ε).domRestrict Θ.collar ∘
          fun c => ⟨(c, collarEnd right), hmem c⟩ := rfl
    rw [e]
    exact Θ.isEmbeddingOn_collar.2.2.comp ((isEmbedding_prodMkLeft _).codRestrict _ _)

/-- The width of a thickened embedding leaves room for the part `C × [0, 1]`, on which the
collar is the `Φ` of the source: the interval `[0, 1]` lies in its collar interval. -/
theorem Icc_subset_collarInterval_width : Icc (0 : ℝ) 1 ⊆ collarInterval right Θ.ε :=
  Icc_subset_collarInterval right Θ.ε_pos

/-- The image of `push` misses the part `C × [0, 1]` of the collar, in particular the two
curves `ξ (C)` and `μ (C)` at the levels `0` and `1`. -/
theorem collar_notMem_range_push (c : C) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Θ.collar (c, s) ∉ range Θ.push := fun h =>
  disjoint_left.1 Θ.disjoint h ⟨(c, s), ⟨mem_univ _, hs⟩, rfl⟩

/-- `push` is injective. -/
theorem injective_push : Injective Θ.push :=
  (isEmbeddingOn_univ_iff.1 Θ.isEmbeddingOn_push).2.2.injective

/-- At every time of `[0, 1]` the isotopy is injective. -/
theorem injective_isotopy {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Injective (Θ.isotopy t) :=
  (isEmbeddingOn_univ_iff.1 (Θ.isEmbeddingOn_isotopy t ht)).2.2.injective

/-- `push` fixes every point outside the image of the collar. -/
theorem push_eq_self_of_notMem {x : M}
    (hx : x ∉ Θ.collar '' univ ×ˢ collarInterval right Θ.ε) : Θ.push x = x := by
  rw [← Θ.isotopy_one]
  exact Θ.isotopy_of_notMem 1 ⟨zero_le_one, le_rfl⟩ x hx

/-- `push` carries the image of the collar into itself. -/
theorem push_mem_image_collar {x : M}
    (hx : x ∈ Θ.collar '' univ ×ˢ collarInterval right Θ.ε) :
    Θ.push x ∈ Θ.collar '' univ ×ˢ collarInterval right Θ.ε := by
  by_contra h
  have e : Θ.push (Θ.push x) = Θ.push x := Θ.push_eq_self_of_notMem h
  rw [Θ.injective_push e] at h
  exact h hx

/-- When the 1-manifold is not empty, `push` is not the identity: it moves the points of the
part `C × [0, 1]` of the collar. -/
theorem push_ne_id [Nonempty C] : Θ.push ≠ id := fun h => by
  obtain ⟨c⟩ := ‹Nonempty C›
  exact Θ.collar_notMem_range_push c (s := 0) ⟨le_rfl, zero_le_one⟩
    ⟨Θ.collar (c, 0), by rw [h]; rfl⟩

/-- A thickened embedding of the empty 1-manifold is trivial: `push` is the identity and the
isotopy stays at the identity. -/
theorem push_eq_id_of_isEmpty [IsEmpty C] :
    Θ.push = id ∧ ∀ t ∈ Icc (0 : ℝ) 1, Θ.isotopy t = id := by
  have h : ∀ x : M, x ∉ Θ.collar '' univ ×ˢ collarInterval right Θ.ε := by
    rintro x ⟨p, -, -⟩
    exact isEmptyElim p.1
  exact ⟨funext fun x => Θ.push_eq_self_of_notMem (h x),
    fun t ht => funext fun x => Θ.isotopy_of_notMem t ht x (h x)⟩

/-- A surface without boundary points admits no thickened embedding of a nonempty
1-manifold. -/
theorem isEmpty_of_boundary_eq_empty [Nonempty C] (h : (𝓡∂ 2).boundary M = ∅) :
    IsEmpty (ThickenedEmbedding right C M) := by
  refine ⟨fun Θ => ?_⟩
  obtain ⟨c⟩ := ‹Nonempty C›
  have := Θ.collar_mem_boundary c
  rw [h] at this
  exact this

/-- Only the values of the collar on the collar matter: a map that agrees with the collar there
is the collar of a thickened embedding with the same width, `push` and isotopy. -/
theorem exists_collar_eq_of_eqOn {Ξ : C × ℝ → M}
    (h : ∀ p ∈ (univ : Set C) ×ˢ collarInterval right Θ.ε, Ξ p = Θ.collar p) :
    ∃ Θ' : ThickenedEmbedding right C M,
      Θ'.collar = Ξ ∧ Θ'.ε = Θ.ε ∧ Θ'.push = Θ.push ∧ Θ'.isotopy = Θ.isotopy := by
  have h1 : Ξ '' univ ×ˢ collarInterval right Θ.ε =
      Θ.collar '' univ ×ˢ collarInterval right Θ.ε := image_congr h
  have h2 : Ξ '' univ ×ˢ Icc 0 1 = Θ.collar '' univ ×ˢ Icc 0 1 :=
    image_congr fun p hp => h p ⟨hp.1, Icc_subset_collarInterval right Θ.ε_pos hp.2⟩
  exact ⟨{ ε := Θ.ε
           ε_pos := Θ.ε_pos
           collar := Ξ
           push := Θ.push
           isotopy := Θ.isotopy
           isEmbeddingOn_collar := Θ.isEmbeddingOn_collar.congr h
           collar_mem_boundary := fun c => by
             rw [h _ ⟨mem_univ _, collarEnd_mem_collarInterval right Θ.ε_pos⟩]
             exact Θ.collar_mem_boundary c
           isEmbeddingOn_push := Θ.isEmbeddingOn_push
           disjoint := h2 ▸ Θ.disjoint
           contMDiffOn_isotopy := Θ.contMDiffOn_isotopy
           isEmbeddingOn_isotopy := Θ.isEmbeddingOn_isotopy
           isotopy_zero := Θ.isotopy_zero
           isotopy_one := Θ.isotopy_one
           isotopy_of_notMem := fun t ht x hx => Θ.isotopy_of_notMem t ht x (h1 ▸ hx) },
    rfl, rfl, rfl, rfl⟩

/-- Only the isotopy at the times of `[0, 1]` matters: a family that agrees with the isotopy
at these times is the isotopy of a thickened embedding with the same width, collar and
`push`. -/
theorem exists_isotopy_eq_of_eqOn {Λ : ℝ → M → M}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Λ t = Θ.isotopy t) :
    ∃ Θ' : ThickenedEmbedding right C M,
      Θ'.isotopy = Λ ∧ Θ'.ε = Θ.ε ∧ Θ'.collar = Θ.collar ∧ Θ'.push = Θ.push :=
  ⟨{ ε := Θ.ε
     ε_pos := Θ.ε_pos
     collar := Θ.collar
     push := Θ.push
     isotopy := Λ
     isEmbeddingOn_collar := Θ.isEmbeddingOn_collar
     collar_mem_boundary := Θ.collar_mem_boundary
     isEmbeddingOn_push := Θ.isEmbeddingOn_push
     disjoint := Θ.disjoint
     contMDiffOn_isotopy := Θ.contMDiffOn_isotopy.congr fun p hp => by rw [h p.2 hp.2]
     isEmbeddingOn_isotopy := fun t ht => by rw [h t ht]; exact Θ.isEmbeddingOn_isotopy t ht
     isotopy_zero := by rw [h 0 ⟨le_rfl, zero_le_one⟩]; exact Θ.isotopy_zero
     isotopy_one := by rw [h 1 ⟨zero_le_one, le_rfl⟩]; exact Θ.isotopy_one
     isotopy_of_notMem := fun t ht x hx => by rw [h t ht]; exact Θ.isotopy_of_notMem t ht x hx },
    rfl, rfl, rfl, rfl⟩

end ThickenedEmbedding

/-! ### Thickened embeddings of the line in the boundary of the half-plane -/

open HalfPlaneCollar in
/-- The collar `HalfPlaneCollar.collar σ τ`, the shift by `2` and the shifts by `2 t` make up a
thickened embedding of the line in the boundary of the half-plane, of width `1`, when the
collar interval is the set of `s` with `σ s + τ` in `(-1, 1]`, its end goes to `1` and `[0, 1]`
goes into `[0, 1]`. -/
theorem exists_halfPlane_of_affine (right : Bool) {σ τ : ℝ} (hσ : σ ≠ 0)
    (hI : ∀ s, s ∈ collarInterval right 1 ↔ σ * s + τ ∈ Ioc (-1 : ℝ) 1)
    (hend : σ * collarEnd right + τ = 1)
    (hΦ : ∀ s ∈ Icc (0 : ℝ) 1, σ * s + τ ∈ Icc (0 : ℝ) 1)
    (hU : UniqueDiffOn ℝ (collarInterval right 1)) :
    ∃ Θ : ThickenedEmbedding right (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 2),
      Θ.ε = 1 ∧ Θ.collar = collar σ τ ∧ Θ.push = shift 2 ∧
        Θ.isotopy = fun t => shift (2 * t) := by
  have hT : ∀ s ∈ collarInterval right 1, σ * s + τ ∈ Ioc (-1 : ℝ) 1 := fun s hs => (hI s).1 hs
  have hshift : ∀ b : ℝ, 0 ≤ b → IsEmbeddingOn (𝓡∂ 2) (𝓡∂ 2) (shift b) univ := fun b hb =>
    isEmbeddingOn_univ_iff.2
      ⟨contMDiff_shift hb, injective_mfderiv_shift hb, isEmbedding_shift hb⟩
  exact ⟨{ ε := 1
           ε_pos := one_pos
           collar := collar σ τ
           push := shift 2
           isotopy := fun t => shift (2 * t)
           isEmbeddingOn_collar := ⟨contMDiffOn_collar hT,
             fun _ hp => injective_mfderivWithin_collar hσ hT hU hp,
             isEmbedding_domRestrict_collar hσ hT⟩
           collar_mem_boundary := fun _ => collar_mem_boundary hend
           isEmbeddingOn_push := hshift 2 zero_le_two
           disjoint := by
             refine disjoint_left.2 ?_
             rintro _ ⟨y, rfl⟩ ⟨p, hp, hpy⟩
             have h1 := le_shift_val_zero zero_le_two y
             have h2 := collar_val_zero_le_one (hΦ _ hp.2)
             rw [hpy] at h2
             linarith
           contMDiffOn_isotopy := contMDiffOn_shift (k := fun t => 2 * t) (by fun_prop)
             fun t ht => by linarith [ht.1]
           isEmbeddingOn_isotopy := fun t ht => hshift (2 * t) (by linarith [ht.1])
           isotopy_zero := by
             show shift (2 * 0) = id
             rw [mul_zero, shift_zero]
           isotopy_one := by
             show shift (2 * 1) = shift 2
             rw [mul_one]
           isotopy_of_notMem := fun t _ x hx => by
             obtain ⟨p, hp, rfl⟩ := exists_collar_eq (τ := τ) hσ x
             exact absurd ⟨p, ⟨mem_univ _, (hI _).2 hp⟩, rfl⟩ hx },
    rfl, rfl, rfl, rfl⟩

open HalfPlaneCollar in
/-- A thickened right embedding and a thickened left embedding of the line in the boundary of
the closed half-plane, both of width `1`. On the right the collar sends `(c, s)`,
`-1 < s ≤ 1`, to the point `((1 - s) / (1 + s), c)`; on the left it sends `(c, s)`,
`0 ≤ s < 2`, to `(s / (2 - s), c)`. In both, `push` is the shift by `(2, 0)` and the isotopy
at the time `t` of `[0, 1]` the shift by `(2 t, 0)`. -/
theorem exists_halfPlane (right : Bool) :
    ∃ Θ : ThickenedEmbedding right (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 2),
      Θ.ε = 1 ∧
      (∀ c, ∀ s ∈ collarInterval right 1, (Θ.collar (c, s)).1 =
        !₂[if right then (1 - s) / (1 + s) else s / (2 - s), c 0]) ∧
      (∀ x, (Θ.push x).1 = x.1 + !₂[2, 0]) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (Θ.isotopy t x).1 = x.1 + !₂[2 * t, 0] := by
  cases right
  · obtain ⟨Θ, hε, hc, hp, hi⟩ := exists_halfPlane_of_affine false (σ := -1) (τ := 1)
      (by norm_num)
      (fun s => by
        show s ∈ Ico (0 : ℝ) (1 + 1) ↔ _
        constructor
        · rintro ⟨h0, h1⟩
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h0, h1⟩
          exact ⟨by linarith, by linarith⟩)
      (by show (-1 : ℝ) * 0 + 1 = 1; norm_num)
      (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (uniqueDiffOn_Ico _ _)
    refine ⟨Θ, hε, fun c s hs => ?_, fun x => ?_, fun t ht x => ?_⟩
    · have hs' : s ∈ Ico (0 : ℝ) (1 + 1) := hs
      rw [hc, collar_val ⟨by linarith [hs'.2], by linarith [hs'.1]⟩]
      have e : height (-1 * s + 1) = s / (2 - s) := by
        unfold height
        congr 1 <;> ring
      show !₂[height (-1 * s + 1), c 0] = !₂[s / (2 - s), c 0]
      rw [e]
    · rw [hp, shift_val zero_le_two]
    · rw [hi, shift_val (by linarith [ht.1])]
  · obtain ⟨Θ, hε, hc, hp, hi⟩ := exists_halfPlane_of_affine true (σ := 1) (τ := 0)
      one_ne_zero
      (fun s => by
        show s ∈ Ioc (-1 : ℝ) 1 ↔ _
        rw [one_mul, add_zero])
      (by show (1 : ℝ) * 1 + 0 = 1; norm_num)
      (fun s hs => by rwa [one_mul, add_zero])
      (uniqueDiffOn_Ioc _ _)
    refine ⟨Θ, hε, fun c s hs => ?_, fun x => ?_, fun t ht x => ?_⟩
    · have hs' : s ∈ Ioc (-1 : ℝ) 1 := hs
      rw [hc, collar_val (by rwa [one_mul, add_zero])]
      have e : height (1 * s + 0) = (1 - s) / (1 + s) := by
        unfold height
        rw [one_mul, add_zero]
      show !₂[height (1 * s + 0), c 0] = !₂[(1 - s) / (1 + s), c 0]
      rw [e]
    · rw [hp, shift_val zero_le_two]
    · rw [hi, shift_val (by linarith [ht.1])]

open HalfPlaneCollar in
/-- In the closed half-plane the end of the collar of a thickened embedding lies on the line
where the first coordinate vanishes. -/
theorem ThickenedEmbedding.collar_end_val_zero {right : Bool} {C : Type*} [TopologicalSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C] [IsManifold (𝓡 1) ∞ C]
    (Θ : ThickenedEmbedding right C (EuclideanHalfSpace 2)) (c : C) :
    (Θ.collar (c, collarEnd right)).1 0 = 0 :=
  (mem_boundary_iff _).1 (Θ.collar_mem_boundary c)

open HalfPlaneCollar in
/-- The part `C × [0, 1]` of the collar `(c, s) ↦ ((1 - s) / (1 + s), c)` of the half-plane is
the closed strip where the first coordinate is at most `1`, so a thickened right embedding
with this collar pushes every point to a first coordinate greater than `1`, the line at `1`
itself excluded. -/
theorem ThickenedEmbedding.one_lt_push_val_zero
    (Θ : ThickenedEmbedding true (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 2))
    (hΘ : EqOn Θ.collar (HalfPlaneCollar.collar 1 0) (univ ×ˢ Icc 0 1))
    (x : EuclideanHalfSpace 2) : 1 < (Θ.push x).1 0 := by
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨p, hu, hp⟩ := exists_collar_eq (σ := 1) (τ := 0) one_ne_zero (Θ.push x)
  have h : height (1 * p.2 + 0) ≤ 1 := by
    rw [← hp, collar_val hu] at hle
    simpa using hle
  unfold height at h
  rw [div_le_one (by linarith [hu.1])] at h
  have hs : p.2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hu.2]⟩
  exact disjoint_left.1 Θ.disjoint ⟨x, rfl⟩ ⟨p, ⟨mem_univ _, hs⟩, (hΘ ⟨mem_univ _, hs⟩).trans hp⟩

end Manifold
