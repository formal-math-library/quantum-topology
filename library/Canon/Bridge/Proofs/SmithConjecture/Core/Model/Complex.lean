/-
Smooth complexes with a linear symmetry over a periodic map of a three-manifold.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.Subdivision
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Perturb

/-!
# Equivariant smooth complexes

An equivariant complex of a periodic map of a 3-manifold is a smooth complex in a vector space
with a periodic linear map which the map of the complex carries to the given one.  A perturbation
of the manifold in a chart whose translates are disjoint extends equivariantly, so an equivariant
complex can be made affine in the chart and in all its translates at once.

## Main results

* `SmithConjecture.IsEquivariantComplex`: equivariant complexes.
* `SmithConjecture.exists_equivariant_extension`: equivariant extensions of local motions.
* `SmithConjecture.IsEquivariantComplex.exists_perturbation`: equivariant straightening.
-/

open Set Function Filter Geometry
open scoped Manifold ContDiff Topology

noncomputable section

namespace SmithConjecture

open Canon

variable {M : Type*} [TopologicalSpace M] {g : M → M} {p : ℕ}

omit [TopologicalSpace M] in
/-- Iterates of a periodic map with exponents equal modulo the period agree. -/
theorem iterate_eq_of_modEq (hper : g^[p] = id) {a b : ℕ} (h : a % p = b % p) :
    g^[a] = g^[b] := by
  have key : ∀ c, g^[c] = g^[c % p] := fun c ↦ by
    conv_lhs => rw [← Nat.mod_add_div c p, iterate_add, iterate_mul, hper, iterate_id, comp_id]
  rw [key a, key b, h]

omit [TopologicalSpace M] in
/-- An iterate of a periodic map is undone by another one. -/
theorem iterate_mul_sub (hp : 0 < p) (hper : g^[p] = id) (j : ℕ) (z : M) :
    g^[p * j - j] (g^[j] z) = z := by
  rw [← iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left j hp),
    iterate_eq_of_modEq hper (b := 0) (by simp)]
  rfl

omit [TopologicalSpace M] in
/-- An iterate of a periodic map undoes another one. -/
theorem iterate_sub_mul (hp : 0 < p) (hper : g^[p] = id) (j : ℕ) (z : M) :
    g^[j] (g^[p * j - j] z) = z := by
  rw [← iterate_add_apply, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left j hp),
    iterate_eq_of_modEq hper (b := 0) (by simp)]
  rfl

/-- The iterates of a continuous periodic map are homeomorphisms. -/
theorem exists_homeomorph_iterate (hp : 0 < p) (hper : g^[p] = id) (hg : Continuous g) (j : ℕ) :
    ∃ e : M ≃ₜ M, ⇑e = g^[j] :=
  ⟨⟨⟨g^[j], g^[p * j - j], iterate_mul_sub hp hper j, iterate_sub_mul hp hper j⟩,
    hg.iterate j, hg.iterate _⟩, rfl⟩

/-- A motion inside an open set with disjoint translates extends to one which commutes with the
periodic map and fixes the points no translate of which is moved. -/
theorem exists_equivariant_extension [T2Space M] (hp : 0 < p) (hper : g^[p] = id)
    (hg : Continuous g) {U : Set M} (hU : IsOpen U)
    (hdisj : ∀ i, 0 < i → i < p → Disjoint (g^[i] '' U) U) {A : Set M} (hA : IsCompact A)
    (hAU : A ⊆ U) (Ψ₀ : M ≃ₜ M) (hfix : ∀ z ∉ A, Ψ₀ z = z) :
    ∃ Ψ : M ≃ₜ M, (∀ z ∈ U, Ψ z = Ψ₀ z) ∧ (∀ z, Ψ (g z) = g (Ψ z)) ∧
      ∀ z, (∀ i, g^[i] z ∉ A) → Ψ z = z := by
  classical
  have hU₀ : ∀ (f : M ≃ₜ M), (∀ z ∉ A, f z = z) → ∀ z ∈ U, f z ∈ U := fun f hf z hz ↦ by
    by_contra hfz
    exact hfz (by rwa [f.injective (hf _ fun h ↦ hfz (hAU h))])
  have hfix' : ∀ z ∉ A, Ψ₀.symm z = z := fun z hz ↦ by
    conv_lhs => rw [← hfix z hz]
    exact Ψ₀.symm_apply_apply z
  -- a point enters `U` at one exponent only, modulo the period
  have huniq : ∀ {z : M} {i j : ℕ}, g^[i] z ∈ U → g^[j] z ∈ U → i % p = j % p := by
    intro z i j hi hj
    rw [iterate_eq_of_modEq hper (Nat.mod_mod i p).symm] at hi
    rw [iterate_eq_of_modEq hper (Nat.mod_mod j p).symm] at hj
    have key : ∀ {a b : ℕ}, a < b → b < p → g^[a] z ∈ U → g^[b] z ∉ U := fun {a b} hab hb ha h ↦
      (hdisj (b - a) (by omega) (by omega)).le_bot
        ⟨⟨_, ha, by rw [← iterate_add_apply, Nat.sub_add_cancel hab.le]⟩, h⟩
    rcases lt_trichotomy (i % p) (j % p) with h | h | h
    · exact absurd hj (key h (Nat.mod_lt _ hp) hi)
    · exact h
    · exact absurd hi (key h (Nat.mod_lt _ hp) hj)
  let ext : (M ≃ₜ M) → M → M := fun f z ↦
    if h : ∃ i, g^[i] z ∈ U then g^[p * h.choose - h.choose] (f (g^[h.choose] z)) else z
  have hext : ∀ (f : M ≃ₜ M) {z : M} {j : ℕ}, g^[j] z ∈ U →
      ext f z = g^[p * j - j] (f (g^[j] z)) := by
    intro f z j hj
    have h : ∃ i, g^[i] z ∈ U := ⟨j, hj⟩
    simp only [ext, dif_pos h]
    have e : g^[h.choose] = g^[j] := iterate_eq_of_modEq hper (huniq h.choose_spec hj)
    set i := h.choose
    rw [e]
    conv_lhs => rw [← iterate_sub_mul hp hper j (f (g^[j] z)), ← congrFun e,
      iterate_mul_sub hp hper i]
  have hstay : ∀ (f : M ≃ₜ M) {z : M}, (∀ i, g^[i] z ∉ A) → (∀ w ∉ A, f w = w) →
      ext f z = z := by
    intro f z hz hf
    by_cases h : ∃ i, g^[i] z ∈ U
    · obtain ⟨j, hj⟩ := h
      rw [hext f hj, hf _ (hz j), iterate_mul_sub hp hper]
    · simp only [ext, dif_neg h]
  have hin : ∀ (f : M ≃ₜ M), (∀ w ∉ A, f w = w) → ∀ {z : M} {j : ℕ}, g^[j] z ∈ U →
      g^[j] (ext f z) = f (g^[j] z) ∧ g^[j] (ext f z) ∈ U := by
    intro f hf z j hj
    rw [hext f hj, iterate_sub_mul hp hper]
    exact ⟨rfl, hU₀ f hf _ hj⟩
  have hcont : ∀ (f : M ≃ₜ M), (∀ w ∉ A, f w = w) → Continuous (ext f) := by
    intro f hf
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    by_cases h : ∃ i, g^[i] z ∈ U
    · obtain ⟨j, hj⟩ := h
      have hev : ∀ᶠ w in 𝓝 z, g^[j] w ∈ U :=
        (hg.iterate j).continuousAt.eventually_mem (hU.mem_nhds hj)
      exact (((hg.iterate _).comp (f.continuous.comp (hg.iterate j))).continuousAt).congr
        (hev.mono fun w hw ↦ (hext f hw).symm)
    · have hev : ∀ᶠ w in 𝓝 z, ∀ i, g^[i] w ∉ A := by
        have hev' : ∀ᶠ w in 𝓝 z, ∀ i ∈ Finset.range p, g^[i] w ∉ A :=
          (eventually_all_finset _).2 fun i _ ↦ (hg.iterate i).continuousAt.eventually_mem
            (hA.isClosed.isOpen_compl.mem_nhds fun hi ↦ h ⟨i, hAU hi⟩)
        exact hev'.mono fun w hw i ↦ by
          rw [iterate_eq_of_modEq hper (Nat.mod_mod i p).symm]
          exact hw _ (Finset.mem_range.2 (Nat.mod_lt _ hp))
      exact continuousAt_id.congr (hev.mono fun w hw ↦ (hstay f hw hf).symm)
  have hinv : ∀ (f : M ≃ₜ M), (∀ w ∉ A, f w = w) → ∀ z, ext f.symm (ext f z) = z := by
    intro f hf z
    by_cases h : ∃ i, g^[i] z ∈ U
    · obtain ⟨j, hj⟩ := h
      obtain ⟨he, hjU⟩ := hin f hf hj
      rw [hext f.symm hjU, he, f.symm_apply_apply, iterate_mul_sub hp hper]
    · have hz : ∀ i, g^[i] z ∉ A := fun i hi ↦ h ⟨i, hAU hi⟩
      rw [hstay f hz hf]
      exact hstay f.symm hz fun w hw ↦ by
        conv_lhs => rw [← hf w hw]
        exact f.symm_apply_apply w
  refine ⟨⟨⟨ext Ψ₀, ext Ψ₀.symm, hinv Ψ₀ hfix, fun z ↦ by simpa using hinv Ψ₀.symm hfix' z⟩,
    hcont Ψ₀ hfix, hcont Ψ₀.symm hfix'⟩, fun z hz ↦ ?_, fun z ↦ ?_, fun z hz ↦ hstay Ψ₀ hz hfix⟩
  · change ext Ψ₀ z = Ψ₀ z
    rw [hext Ψ₀ (j := 0) hz]
    simp
  · change ext Ψ₀ (g z) = g (ext Ψ₀ z)
    by_cases h : ∃ i, g^[i] z ∈ U
    · obtain ⟨i, hi⟩ := h
      have hi' : g^[i + (p - 1) + 1] z ∈ U := by
        rwa [iterate_eq_of_modEq hper (b := i) (by
          rw [Nat.add_assoc, Nat.sub_add_cancel hp, Nat.add_mod_right])]
      set j := i + (p - 1)
      rw [hext Ψ₀ (show g^[j] (g z) ∈ U from by rwa [← iterate_succ_apply]), hext Ψ₀ hi',
        ← iterate_succ_apply' g, ← iterate_succ_apply g j z, Nat.succ_eq_add_one j]
      refine congrFun (iterate_eq_of_modEq hper ?_) _
      rw [Nat.succ_eq_add_one]
      have h1 : p * (j + 1) - (j + 1) + 1 = p * j - j + p := by
        have := Nat.le_mul_of_pos_left j hp
        rw [Nat.mul_succ]
        omega
      rw [h1, Nat.add_mod_right]
    · have hz : ∀ i, g^[i] z ∉ A := fun i hi ↦ h ⟨i, hAU hi⟩
      rw [hstay Ψ₀ hz hfix, hstay Ψ₀ (fun i ↦ by rw [← iterate_succ_apply]; exact hz _) hfix]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A smooth complex with a periodic linear map that the map of the complex carries to `g`. -/
structure IsEquivariantComplex {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (K : SimplicialComplex ℝ G) (L : G ≃L[ℝ] G) (h : G → M) (g : M → M) (p : ℕ) : Prop where
  /-- The complex is smooth. -/
  smooth : IsSmoothComplex K h
  /-- The linear map keeps the space. -/
  mapsTo : MapsTo L K.space K.space
  /-- The linear map has period `p`. -/
  iterate_eq : ∀ x, L^[p] x = x
  /-- The map of the complex commutes with the two maps. -/
  comm : ∀ x ∈ K.space, h (L x) = g (h x)

/-- A smooth complex followed by an iterate of a smooth periodic map is one. -/
theorem isSmoothComplex_iterate_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : SimplicialComplex ℝ G} {h : G → M} (hh : IsSmoothComplex K h) (hp : 0 < p)
    (hper : g^[p] = id) (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g) (j : ℕ) :
    IsSmoothComplex K (g^[j] ∘ h) := by
  have hd : ∀ i, ContMDiff (𝓡 3) (𝓡 3) ∞ g^[i] := fun i ↦ by
    induction i with
    | zero => exact contMDiff_id
    | succ i ih => rw [iterate_succ]; exact ih.comp hg
  refine ⟨hh.finite, fun x hx y hy e ↦ hh.injOn hx hy ?_, fun s hs ↦ ?_⟩
  · have := congrArg (g^[p * j - j]) e
    simpa only [comp_apply, iterate_mul_sub hp hper] using this
  obtain ⟨f, O, hO, hsub, hf, heq, hinj⟩ := hh.smooth s hs
  refine ⟨g^[j] ∘ f, O, hO, hsub, (hd j).comp_contMDiffOn hf, fun x hx ↦ congrArg g^[j] (heq hx),
    fun x hx w hw h0 ↦ hinj x hx w hw ?_⟩
  rw [mfderiv_comp x ((hd j).mdifferentiableAt (by simp))
    ((hf.contMDiffAt (hO.mem_nhds (hsub hx))).mdifferentiableAt (by simp))] at h0
  have hid : g^[p * j - j] ∘ g^[j] = id := funext (iterate_mul_sub hp hper j)
  have hcomp := mfderiv_comp (I := 𝓡 3) (I'' := 𝓡 3) (f x)
    ((hd (p * j - j)).mdifferentiableAt (x := g^[j] (f x)) (by simp))
    ((hd j).mdifferentiableAt (x := f x) (by simp))
  rw [hid, mfderiv_id] at hcomp
  have := DFunLike.congr_fun hcomp (mfderiv 𝓘(ℝ, G) (𝓡 3) f x w)
  exact this.trans ((congrArg (mfderiv (𝓡 3) (𝓡 3) g^[p * j - j] (g^[j] (f x))) h0).trans
    (map_zero _))

namespace IsEquivariantComplex

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {K : SimplicialComplex ℝ G}
  {L : G ≃L[ℝ] G} {h : G → M}

/-- The iterates of the linear map keep the space. -/
theorem iterate_mem (hK : IsEquivariantComplex K L h g p) (j : ℕ) {x : G} (hx : x ∈ K.space) :
    L^[j] x ∈ K.space :=
  hK.mapsTo.iterate j hx

/-- The map of the complex commutes with the iterates. -/
theorem comm_iterate (hK : IsEquivariantComplex K L h g p) (j : ℕ) {x : G} (hx : x ∈ K.space) :
    h (L^[j] x) = g^[j] (h x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply', hK.comm _ (hK.iterate_mem j hx), ih,
      ← iterate_succ_apply' g j]

/-- The image is invariant. -/
theorem mapsTo_image (hK : IsEquivariantComplex K L h g p) (j : ℕ) :
    MapsTo g^[j] (h '' K.space) (h '' K.space) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, hK.iterate_mem j hx, hK.comm_iterate j hx⟩

/-- The interior of the image is invariant. -/
theorem mapsTo_interior (hK : IsEquivariantComplex K L h g p) (hp : 0 < p) (hper : g^[p] = id)
    (hg : Continuous g) (j : ℕ) :
    MapsTo g^[j] (interior (h '' K.space)) (interior (h '' K.space)) := by
  intro z hz
  obtain ⟨e, he⟩ := exists_homeomorph_iterate hp hper hg j
  have := mem_image_of_mem e hz
  rw [e.image_interior, he] at this
  exact interior_mono (hK.mapsTo_image j).image_subset this

variable [T2Space M] [FiniteDimensional ℝ G] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- **Equivariant straightening**: in a chart with disjoint translates a fine secant map, blended
by a cut-off function, gives a motion of the manifold commuting with `g` after which a subdivision
is again an equivariant complex. -/
theorem exists_perturbation (hK : IsEquivariantComplex K L h g p) (hp : 0 < p)
    (hper : g^[p] = id) (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g) {φ : OpenPartialHomeomorph M F}
    (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, F) ∞ φ φ.source)
    (hφ' : ContMDiffOn 𝓘(ℝ, F) (𝓡 3) ∞ φ.symm φ.target)
    (hdisj : ∀ i, 0 < i → i < p → Disjoint (g^[i] '' φ.source) φ.source) {β : F → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hβc : HasCompactSupport β)
    (hβQ : tsupport β ⊆ φ '' (φ.source ∩ interior (h '' K.space))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K₀ : SimplicialComplex ℝ G) (Ψ : M ≃ₜ M) (su : G → F),
      K₀.space = K.space ∧ IsEquivariantComplex K₀ L (Ψ ∘ h) g p ∧
      IsPiecewiseAffineOn su K.space ∧ (∀ z, Ψ (g z) = g (Ψ z)) ∧
      (∀ z, (∀ i, g^[i] z ∉ φ.symm '' tsupport β) → Ψ z = z) ∧
      ∀ z ∈ φ.source, Ψ z ∈ φ.source ∧
        φ (Ψ z) = φ z + β (φ z) • (su (Function.invFunOn h K.space z) - φ z) ∧
        ‖φ (Ψ z) - φ z‖ ≤ δ := by
  classical
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  set A := φ.symm '' tsupport β
  have hsuppT : tsupport β ⊆ φ.target := fun q hq ↦ by
    obtain ⟨z, hz, rfl⟩ := hβQ hq
    exact φ.map_source hz.1
  have hA : IsCompact A := hβc.image_of_continuousOn (φ.continuousOn_symm.mono hsuppT)
  have hAU : A ⊆ φ.source := by
    rintro _ ⟨q, hq, rfl⟩
    exact φ.map_target (hsuppT hq)
  obtain ⟨N, e, he⟩ := exists_isVertexNumbering hK.smooth.finite
  obtain ⟨n, Ψ₀, hΨ₀id, hΨ₀, hΨK⟩ :=
    (hK.smooth.eventually_exists_perturbation hφ hφ' he hβ hβc hβQ hδ).exists
  set su := secantMap K e n (φ ∘ h)
  have hsu := isPiecewiseAffineOn_secantMap (n := n) he hK.smooth.finite (φ ∘ h)
  obtain ⟨K₁, hK₁, hsub₁, haff⟩ := exists_isSubdivision_eqOn_vertexMap hK.smooth.finite hsu
  have hh₁ := hΨK K₁ hK₁ hsub₁ haff
  obtain ⟨Ψ, hΨU, hΨg, hΨid⟩ := exists_equivariant_extension hp hper hg.continuous φ.open_source
    hdisj hA hAU Ψ₀ hΨ₀id
  have hΨiter : ∀ j z, Ψ (g^[j] z) = g^[j] (Ψ z) := fun j z ↦ by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply', hΨg, ih, ← iterate_succ_apply' g j]
  -- faces so small that each goes into one translate of the chart or misses all the moved sets
  have hgc := hg.continuous
  let c : Option ℕ → Set M := fun o ↦
    o.elim (⋂ i ∈ Finset.range p, (g^[i] ⁻¹' A)ᶜ) fun j ↦ g^[j] ⁻¹' φ.source
  have hco : ∀ o, IsOpen (c o) := fun o ↦ by
    cases o with
    | none => exact isOpen_biInter_finset fun i _ ↦
        hA.isClosed.isOpen_compl.preimage (hgc.iterate i)
    | some j => exact φ.open_source.preimage (hgc.iterate j)
  choose W hW hWeq using fun o ↦ continuousOn_iff'.1 hK.smooth.continuousOn (c o) (hco o)
  obtain ⟨δ₁, hδ₁, hball⟩ := lebesgue_number_lemma_of_metric hK.smooth.isCompact_space hW
    fun x hx ↦ by
      by_cases hxA : ∃ i ∈ Finset.range p, g^[i] (h x) ∈ A
      · obtain ⟨i, -, hi⟩ := hxA
        exact mem_iUnion.2 ⟨some i, ((hWeq (some i)).subset ⟨hAU hi, hx⟩).1⟩
      · refine mem_iUnion.2 ⟨none, ((hWeq none).subset ⟨?_, hx⟩).1⟩
        simpa [c] using hxA
  obtain ⟨K₀, hK₀, hsub₀, himg, -, -, -, hdia⟩ := exists_symmetric_subdivision hK₁ hp
    hK.iterate_eq (by rw [hsub₁.space_eq]; exact hK.mapsTo) ∅ (S := ∅) finite_empty (half_pos hδ₁)
  have hsp : K₀.space = K.space := hsub₀.space_eq.trans hsub₁.space_eq
  refine ⟨K₀, Ψ, su, hsp, ⟨⟨hK₀, ?_, fun s hs ↦ ?_⟩, hsp.symm ▸ hK.mapsTo, hK.iterate_eq,
    fun x hx ↦ by simp only [comp_apply, hK.comm x (hsp ▸ hx), hΨg]⟩, hsu, hΨg, hΨid,
    fun z hz ↦ by rw [hΨU z hz]; exact hΨ₀ z hz⟩
  · rw [hsp]
    exact Ψ.injective.comp_injOn hK.smooth.injOn
  have hspace : convexHull ℝ (s : Set G) ⊆ K.space := hsp ▸ K₀.convexHull_subset_space hs
  obtain ⟨x₀, hx₀⟩ : (convexHull ℝ (s : Set G)).Nonempty :=
    convexHull_nonempty_iff.2 (Finset.coe_nonempty.2 (K₀.nonempty_of_mem_faces hs))
  obtain ⟨o, ho⟩ := hball x₀ (hspace hx₀)
  have hco' : ∀ x ∈ convexHull ℝ (s : Set G), h x ∈ c o := fun x hx ↦
    ((hWeq o).superset ⟨ho ((hdia s hs x hx x₀ hx₀).trans_lt (half_lt_self hδ₁)), hspace hx⟩).1
  cases o with
  | none =>
    obtain ⟨f, O, hO, hsO, hf, heq, hinj⟩ :=
      (hK.smooth.of_isSubdivision hK₁ hsub₁).of_isSubdivision hK₀ hsub₀ |>.smooth s hs
    refine ⟨f, O, hO, hsO, hf, fun x hx ↦ ?_, hinj⟩
    rw [← heq hx]
    refine hΨid _ fun i hi ↦ ?_
    have := hco' x hx
    simp only [c, Option.elim_none, mem_iInter, mem_compl_iff, mem_preimage,
      Finset.mem_range] at this
    rw [iterate_eq_of_modEq hper (Nat.mod_mod i p).symm] at hi
    exact this _ (Nat.mod_lt _ hp) hi
  | some j =>
    -- there the map is a translate of the straightened one
    let A' : G →L[ℝ] G := ((L : G →L[ℝ] G) ^ j)
    have hA' : ∀ x, A' x = L^[j] x := fun x ↦ by
      simp only [A', FunLike.coe_pow_eq_iterate, ContinuousLinearEquiv.coe_coe]
    have hsj : ∀ i, s.image (L^[i]) ∈ K₀.faces := fun i ↦ by
      induction i with
      | zero => simpa using hs
      | succ i ih =>
        rw [iterate_succ', ← Finset.image_image]
        exact himg _ ih
    obtain ⟨f, O, hO, hsO, hf, heq, hinj⟩ := (isSmoothComplex_iterate_comp
      (hh₁.of_isSubdivision hK₀ hsub₀) hp hper hg (p * j - j)).smooth _ (hsj j)
    have hmem : ∀ x ∈ convexHull ℝ (s : Set G),
        A' x ∈ convexHull ℝ ((s.image L^[j] : Finset G) : Set G) := fun x hx ↦ by
      have := (A'.toLinearMap.image_convexHull (s : Set G)).subset (mem_image_of_mem _ hx)
      rw [Finset.coe_image, ← funext hA']
      exact this
    refine ⟨f ∘ A', A' ⁻¹' O, hO.preimage A'.continuous, fun x hx ↦ hsO (hmem x hx),
      hf.comp A'.contMDiff.contMDiffOn fun x hx ↦ hx, fun x hx ↦ ?_, fun x hx w hw h0 ↦ ?_⟩
    · have hxU : g^[j] (h x) ∈ φ.source := hco' x hx
      change Ψ (h x) = f (A' x)
      rw [← heq (hmem x hx), comp_apply, comp_apply, hA',
        hK.comm_iterate j (hspace hx), ← hΨU _ hxU, hΨiter, iterate_mul_sub hp hper]
    rw [mfderiv_comp x ((hf.contMDiffAt (hO.mem_nhds (hsO (hmem x hx)))).mdifferentiableAt
      (by simp)) A'.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, A'.fderiv] at h0
    have hw' : A' w ∈ vectorSpan ℝ ((s.image L^[j] : Finset G) : Set G) := by
      rw [Finset.coe_image, ← funext hA']
      exact (A'.toLinearMap.toAffineMap.map_vectorSpan (s := (s : Set G))) ▸
        Submodule.mem_map_of_mem hw
    have h1 : A' w = 0 := hinj _ (hmem x hx) _ hw' h0
    rw [hA'] at h1
    rw [← iterate_mul_sub hp (funext hK.iterate_eq) j w, h1]
    exact Function.iterate_fixed (map_zero L) _

end IsEquivariantComplex

end SmithConjecture
