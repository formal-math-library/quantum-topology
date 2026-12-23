import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseInverse
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.Analysis.Fragmentation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Projections onto the faces of families of manifolds with corners

A family of manifolds with corners in an orthant of coordinate space, a product with the
half-lines near its faces, has near a member finitely many smooth families of projections onto the
members, which on these forget the coordinates of the corner.  Near a point of the corner of
codimension `|I|` a member is the graph of a section of a projection onto the tangent space which
commutes with forgetting `I`.

## Main definitions

* `CobordismSingularities.Structured.Excision.IsFaceFamily`: such families.
* `CobordismSingularities.Structured.Excision.clearCoords`: coordinates forgotten.

## Main results

* `CobordismSingularities.Structured.Excision.HasFaceChart.exists_section`: the section.
* `CobordismSingularities.Structured.Excision.IsFaceFamily.exists_projection`: the projection
  near a point.
* `CobordismSingularities.Structured.Excision.IsFaceFamily.exists_projections`: near a member.
-/

open Set Filter Canon Canon.Bordism
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {r : ℕ}

/-- The coordinates in `I` set to zero. -/
def clearCoords (I : Finset (Fin r)) : (Fin r → ℝ) →L[ℝ] Fin r → ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e p ↦ if p ∈ I then 0 else e p
      map_add' := fun e e' ↦ funext fun p ↦ by by_cases h : p ∈ I <;> simp [h]
      map_smul' := fun a e ↦ funext fun p ↦ by by_cases h : p ∈ I <;> simp [h] }

/-- Forgetting coordinates puts `0` there. -/
@[simp]
theorem clearCoords_apply (I : Finset (Fin r)) (e : Fin r → ℝ) (p : Fin r) :
    clearCoords I e p = if p ∈ I then 0 else e p :=
  rfl

variable {A : Type} [TopologicalSpace A]

/-- A chart of a family near a point `e₀` of the member at `x₀`: a family of maps `Φ` of a
coordinate space, near `a₀` carrying the zero set of `F`, with its kernels, onto the members with
their vectors, with an inverse `g` continuous on them. -/
def HasFaceChart (U : Set A) (x₀ : A) (L : A → Set ((Fin r → ℝ) × (Fin r → ℝ)))
    (e₀ : Fin r → ℝ) : Prop :=
  ∃ (m c : ℕ) (Φ : (Fin m → ℝ) × A → (Fin r → ℝ)) (F : (Fin m → ℝ) → Fin c → ℝ)
    (g : A × (Fin r → ℝ) → Fin m → ℝ),
    IsSmoothAlongFibres Φ (univ ×ˢ U) ∧ ContDiff ℝ ∞ F ∧
      Function.Surjective (fderiv ℝ F (g (x₀, e₀))) ∧
      (∀ w, fderiv ℝ F (g (x₀, e₀)) w = 0 → fibreDeriv Φ (g (x₀, e₀), x₀) w = 0 → w = 0) ∧
      ContinuousWithinAt g {q | (q.2, 0) ∈ L q.1} (x₀, e₀) ∧
      (∀ x ∈ U, (Φ (g (x₀, e₀), x), 0) ∈ L x) ∧
      ∀ᶠ q in 𝓝[{q | (q.2, 0) ∈ L q.1}] (x₀, e₀), F (g q) = 0 ∧ Φ (g q, q.1) = q.2 ∧
        ∀ u, (q.2, u) ∈ L q.1 ↔
          ∃ w, fderiv ℝ F (g q) w = 0 ∧ fibreDeriv Φ (g q, q.1) w = u

/-- **The section near a point.**  Near a point of the member at `x₀` the members are, through
a projection onto the vectors along it, graphs of a section, onto whose vectors it is surjective. -/
theorem HasFaceChart.exists_section {U : Set A} {x₀ : A}
    {L : A → Set ((Fin r → ℝ) × (Fin r → ℝ))} {e₀ : Fin r → ℝ} (hch : HasFaceChart U x₀ L e₀)
    (hU : IsOpen U) (hx : x₀ ∈ U) (he₀ : (e₀, 0) ∈ L x₀) {T : Submodule ℝ (Fin r → ℝ)}
    (hT' : ∀ u, u ∈ T ↔ (e₀, u) ∈ L x₀) (π : (Fin r → ℝ) →L[ℝ] T) (hπ : ∀ v : T, π v = v) :
    ∃ (D : Set (T × A)) (Z : T × A → Fin r → ℝ) (O : Set (A × (Fin r → ℝ)))
      (a : A → Fin r → ℝ), IsOpen D ∧ (π e₀, x₀) ∈ D ∧ IsSmoothAlongFibres Z D ∧
      Z (π e₀, x₀) = e₀ ∧ IsOpen O ∧ (x₀, e₀) ∈ O ∧ ContinuousAt a x₀ ∧ a x₀ = e₀ ∧
      (∀ x ∈ U, (a x, 0) ∈ L x) ∧ (∀ q ∈ D, π (Z q) = q.1) ∧
      ∀ q ∈ O, (q.2, 0) ∈ L q.1 → (π q.2, q.1) ∈ D ∧ Z (π q.2, q.1) = q.2 ∧
        (∀ u, (q.2, u) ∈ L q.1 → fibreDeriv Z (π q.2, q.1) (π u) = u) ∧
        ∀ v : T, ∃ u, (q.2, u) ∈ L q.1 ∧ π u = v := by
  obtain ⟨m, cF, Φ, F, g, hΦ, hF, hFs, hinj, hg, hbase, hev⟩ := hch
  obtain ⟨hF₀, hΦ₀, htan⟩ := hev.self_of_nhdsWithin (show (x₀, e₀) ∈ _ from he₀)
  set a₀ := g (x₀, e₀)
  set Ψ : (Fin m → ℝ) × A → T × (Fin cF → ℝ) := fun q ↦ (π (Φ q), F q.1)
  have hopen : IsOpen (univ ×ˢ U : Set ((Fin m → ℝ) × A)) := isOpen_univ.prod hU
  have hΨ : IsSmoothAlongFibres Ψ (univ ×ˢ U) :=
    (hΦ.comp_left π).prodMk (IsSmoothAlongFibres.of_contDiff hF)
  have hDΨ : ∀ q ∈ (univ ×ˢ U : Set ((Fin m → ℝ) × A)), ∀ w,
      fibreDeriv Ψ q w = (π (fibreDeriv Φ q w), fderiv ℝ F q.1 w) := fun q hq w ↦ by
    have h1 := ((π.hasFDerivAt.comp q.1 (hΦ.hasFDerivAt hq)).prodMk
      ((hF.differentiable (by simp)) q.1).hasFDerivAt).fderiv
    exact DFunLike.congr_fun h1 w
  have hmem₀ : (a₀, x₀) ∈ (univ ×ˢ U : Set ((Fin m → ℝ) × A)) := ⟨trivial, hx⟩
  have hT : ∀ w, fderiv ℝ F a₀ w = 0 →
      (π (fibreDeriv Φ (a₀, x₀) w) : Fin r → ℝ) = fibreDeriv Φ (a₀, x₀) w := fun w hw ↦
    congrArg Subtype.val (hπ ⟨_, (hT' _).2 ((htan _).2 ⟨w, hw, rfl⟩)⟩)
  have hbij : Function.Bijective (fibreDeriv Ψ (a₀, x₀)) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun w hw ↦ ?_, fun v ↦ ?_⟩
    · rw [hDΨ _ hmem₀, Prod.mk_eq_zero] at hw
      exact hinj w hw.2 ((hT w hw.2).symm.trans (congrArg Subtype.val hw.1))
    · obtain ⟨w₁, hw₁⟩ := hFs v.2
      obtain ⟨w₂, hw₂, hw₂v⟩ := (htan _).1 ((hT' _).1 (v.1 - π (fibreDeriv Φ (a₀, x₀) w₁)).2)
      refine ⟨w₁ + w₂, (hDΨ _ hmem₀ _).trans (Prod.ext ?_ ?_)⟩
      · show π (fibreDeriv Φ (a₀, x₀) (w₁ + w₂)) = v.1
        rw [map_add, map_add, show fibreDeriv Φ (a₀, x₀) w₂ = _ from hw₂v, hπ, add_sub_cancel]
      · show fderiv ℝ F a₀ (w₁ + w₂) = v.2
        rw [map_add, hw₁, hw₂, add_zero]
  obtain ⟨G, hq₀, hGU, hG, hGs⟩ := hΨ.exists_openPartialHomeomorph hopen hmem₀
    (LinearEquiv.ofBijective (fibreDeriv Ψ (a₀, x₀)).toLinearMap hbij).toContinuousLinearEquiv
    (ContinuousLinearMap.ext fun w ↦ rfl)
  set c₀ : T := π e₀
  have hG₀ : G (a₀, x₀) = ((c₀, 0), x₀) := by rw [hG _ hq₀]; simp [Ψ, c₀, hF₀, hΦ₀, a₀]
  set J : T →L[ℝ] T × (Fin cF → ℝ) := ContinuousLinearMap.inl ℝ _ _
  set D₁ : Set (T × A) := {q | (J q.1, q.2) ∈ G.target}
  have hD₁ : IsOpen D₁ := G.open_target.preimage (by fun_prop)
  set H : T × A → (Fin m → ℝ) := fun q ↦ (G.symm (J q.1, q.2)).1
  have hH : IsSmoothAlongFibres H D₁ := hGs.comp_right G.open_target J
  have hHG : ∀ q ∈ D₁, (H q, q.2) ∈ G.source ∧ Ψ (H q, q.2) = (q.1, 0) := fun q hq ↦ by
    have h1 := G.map_target hq
    have h2 := G.right_inv hq
    rw [hG _ h1] at h2
    have h3 : (G.symm (J q.1, q.2)).2 = q.2 := congrArg Prod.snd h2
    have h4 : G.symm (J q.1, q.2) = (H q, q.2) := Prod.ext rfl h3
    exact ⟨h4 ▸ h1, h4 ▸ (congrArg Prod.fst h2 :)⟩
  set Z : T × A → (Fin r → ℝ) := fun q ↦ Φ (H q, q.2)
  have hZ : IsSmoothAlongFibres Z D₁ :=
    hΦ.comp hH hD₁ hopen fun q hq ↦ ⟨trivial, (hGU (hHG q hq).1).2⟩
  have hc₀ : (c₀, x₀) ∈ D₁ := by
    show ((c₀, 0), x₀) ∈ G.target
    exact hG₀ ▸ G.map_source hq₀
  have hHc : H (c₀, x₀) = a₀ := by
    show (G.symm ((c₀, 0), x₀)).1 = a₀
    rw [← hG₀, G.left_inv hq₀]
  have hZc : Z (c₀, x₀) = e₀ := by simp only [Z, hHc]; exact hΦ₀
  obtain ⟨O, hOD, hO, hOe⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  have hgev : ∀ᶠ q in 𝓝 (x₀, e₀), (q.2, 0) ∈ L q.1 →
      (g q, q.1) ∈ G.source ∧ (π q.2, q.1) ∈ D₁ :=
    eventually_nhdsWithin_iff.1 <|
      inter_mem ((hg.prodMk continuousWithinAt_fst).preimage_mem_nhdsWithin
        (G.open_source.mem_nhds hq₀)) <| mem_nhdsWithin_of_mem_nhds <|
          ((π.continuous.comp continuous_snd).prodMk continuous_fst).continuousAt.preimage_mem_nhds
            (x := (x₀, e₀)) (hD₁.mem_nhds hc₀)
  obtain ⟨O', hO'p, hO', hO'e⟩ := eventually_nhds_iff.1 ((hO.eventually_mem hOe).and hgev)
  refine ⟨D₁, Z, O', fun x ↦ Φ (a₀, x), hD₁, hc₀, hZ, hZc, hO', hO'e,
    (hΦ.continuousOn.comp (Continuous.prodMk_right a₀).continuousOn fun x hx ↦
      ⟨trivial, hx⟩).continuousAt (hU.mem_nhds hx), hΦ₀, hbase,
    fun q hq ↦ congrArg Prod.fst (hHG q hq).2, ?_⟩
  intro q hq hL
  obtain ⟨hqO, hgq⟩ := hO'p q hq
  obtain ⟨hgs, hD⟩ := hgq hL
  obtain ⟨hFq, hΦq, htq⟩ := hOD q hqO hL
  have hval : G (g q, q.1) = ((π q.2, 0), q.1) := by rw [hG _ hgs]; simp [Ψ, hFq, hΦq]
  have hHq : H (π q.2, q.1) = g q := by
    show (G.symm ((π q.2, 0), q.1)).1 = g q
    rw [← hval, G.left_inv hgs]
  have hU' : (g q, q.1) ∈ (univ ×ˢ U : Set ((Fin m → ℝ) × A)) := hGU hgs
  refine ⟨hD, by simp only [Z, hHq]; exact hΦq, fun u hu ↦ ?_, fun v' ↦ ?_⟩
  · obtain ⟨w, hw, hwu⟩ := (htq u).1 hu
    have hDHw : fibreDeriv H (π q.2, q.1) (π u) = w := by
      set DG := fibreDeriv (fun y ↦ (G.symm y).1) ((π q.2, 0), q.1)
      have hDH : fibreDeriv H (π q.2, q.1) = DG.comp J :=
        HasFDerivAt.fderiv (HasFDerivAt.comp (g := fun v ↦ (G.symm (v, q.1)).1) (π q.2)
          (hGs.hasFDerivAt (show ((π q.2, 0), q.1) ∈ G.target from hD)) J.hasFDerivAt)
      have hid : ∀ᶠ a in 𝓝 (g q), (G.symm (Ψ (a, q.1), q.1)).1 = a := by
        filter_upwards [(Continuous.prodMk_left q.1).continuousAt.preimage_mem_nhds
          (G.open_source.mem_nhds hgs)] with a ha
        rw [← hG _ ha, G.left_inv ha]
      have h1 : HasFDerivAt (fun a ↦ (G.symm (Ψ (a, q.1), q.1)).1)
          (DG.comp (fibreDeriv Ψ (g q, q.1))) (g q) := by
        refine HasFDerivAt.comp (g := fun v ↦ (G.symm (v, q.1)).1) (g q) ?_ (hΨ.hasFDerivAt hU')
        rw [show Ψ (g q, q.1) = (π q.2, 0) from by simp [Ψ, hFq, hΦq]]
        exact hGs.hasFDerivAt (show ((π q.2, 0), q.1) ∈ G.target from hD)
      have h2 := DFunLike.congr_fun
        (h1.unique ((hasFDerivAt_id (g q)).congr_of_eventuallyEq hid)) w
      rw [hDH]
      simpa [J, hDΨ _ hU', hw, hwu] using h2
    have hDZ : fibreDeriv Z (π q.2, q.1) =
        (fibreDeriv Φ (g q, q.1)).comp (fibreDeriv H (π q.2, q.1)) := by
      refine (HasFDerivAt.comp (g := fun a ↦ Φ (a, q.1)) (π q.2) ?_ (hH.hasFDerivAt hD)).fderiv
      rw [hHq]
      exact hΦ.hasFDerivAt hU'
    rw [hDZ, ContinuousLinearMap.comp_apply, hDHw, hwu]
  · have h1 : HasFDerivAt (fun v ↦ Ψ (H (v, q.1), q.1))
        ((fibreDeriv Ψ (g q, q.1)).comp (fibreDeriv H (π q.2, q.1))) (π q.2) :=
      HasFDerivAt.comp (g := fun e ↦ Ψ (e, q.1)) (π q.2)
        (by rw [hHq]; exact hΨ.hasFDerivAt hU') (hH.hasFDerivAt hD)
    have h2 := DFunLike.congr_fun (h1.unique ((J.hasFDerivAt (x := π q.2)).congr_of_eventuallyEq
        (eventually_of_mem ((hD₁.preimage (Continuous.prodMk_left q.1)).mem_nhds hD)
          fun v hv ↦ (hHG (v, q.1) hv).2))) v'
    rw [ContinuousLinearMap.comp_apply, hDΨ _ hU'] at h2
    exact ⟨_, (htq _).2 ⟨_, congrArg Prod.snd h2, rfl⟩, congrArg Prod.fst h2⟩

/-- A family over `U` of manifolds with corners in the orthant of the coordinates in `P`, given
by their points with vectors along them: where a coordinate in `P` is less than `ε` it is a
product with a half-line of it, every member is at each of its points a manifold cut by the
orthant, and near `x₀` the family has charts and its members are near that at `x₀`. -/
structure IsFaceFamily (P : Finset (Fin r)) (U : Set A) (x₀ : A) (ε : ℝ)
    (L : A → Set ((Fin r → ℝ) × (Fin r → ℝ))) : Prop where
  isOpen : IsOpen U
  mem : x₀ ∈ U
  pos : 0 < ε
  isCompact : IsCompact {e | (e, 0) ∈ L x₀}
  isClosed : ∀ x ∈ U, IsClosed {e | (e, 0) ∈ L x}
  zero_mem : ∀ x ∈ U, ∀ z ∈ L x, (z.1, 0) ∈ L x
  smul_add : ∀ x ∈ U, ∀ e u u', (e, u) ∈ L x → (e, u') ∈ L x → ∀ a a' : ℝ,
    (e, a • u + a' • u') ∈ L x
  nonneg : ∀ x ∈ U, ∀ z ∈ L x, ∀ p ∈ P, 0 ≤ z.1 p
  collar : ∀ x ∈ U, ∀ z ∈ L x, ∀ p ∈ P, z.1 p < ε → ∀ a b : ℝ, 0 ≤ a → a < ε →
    (Function.update z.1 p a, Function.update z.2 p b) ∈ L x
  exists_param : ∀ x ∈ U, ∀ z ∈ L x, ∃ (m : ℕ) (φ : (Fin m → ℝ) → Fin r → ℝ)
    (φ' : (Fin m → ℝ) →L[ℝ] Fin r → ℝ), φ 0 = z.1 ∧ HasStrictFDerivAt φ φ' 0 ∧
      (∀ u, (z.1, u) ∈ L x → u ∈ range φ') ∧
      ∀ᶠ w in 𝓝 0, (∀ p ∈ P, 0 ≤ φ w p) → (φ w, 0) ∈ L x
  exists_chart : ∀ e₀, (e₀, 0) ∈ L x₀ → HasFaceChart U x₀ L e₀
  eventually_subset : ∀ O : Set (Fin r → ℝ), IsOpen O → {e | (e, 0) ∈ L x₀} ⊆ O →
    ∀ᶠ x in 𝓝 x₀, {e | (e, 0) ∈ L x} ⊆ O

namespace IsFaceFamily

variable {P : Finset (Fin r)} {U : Set A} {x₀ : A} {ε : ℝ}
  {L : A → Set ((Fin r → ℝ) × (Fin r → ℝ))}

/-- Coordinates less than `ε` are forgotten along the members. -/
theorem clearCoords_mem (h : IsFaceFamily P U x₀ ε L) {x : A} (hx : x ∈ U)
    {z : (Fin r → ℝ) × (Fin r → ℝ)} (hz : z ∈ L x) {I : Finset (Fin r)}
    (hI : ∀ p ∈ I, p ∈ P ∧ z.1 p < ε) : (clearCoords I z.1, clearCoords I z.2) ∈ L x := by
  induction I using Finset.induction_on with
  | empty => simpa [show ∀ e, clearCoords (∅ : Finset (Fin r)) e = e from fun e ↦ by ext; simp]
  | insert a s ha ih =>
    have hu : ∀ e, Function.update (clearCoords s e) a 0 = clearCoords (insert a s) e := fun e ↦ by
      ext p
      by_cases hp : p = a <;> simp [hp]
    obtain ⟨haP, hae⟩ := hI a (Finset.mem_insert_self a s)
    rw [← hu, ← hu]
    exact h.collar x hx _ (ih fun p hp ↦ hI p (Finset.mem_insert_of_mem hp)) a haP
      (by simpa [ha] using hae) 0 0 le_rfl h.pos

/-- The space of the vectors along a member at a point. -/
def tangentsAt (h : IsFaceFamily P U x₀ ε L) {x : A} (hx : x ∈ U) {e : Fin r → ℝ}
    (he : (e, 0) ∈ L x) : Submodule ℝ (Fin r → ℝ) where
  carrier := {u | (e, u) ∈ L x}
  add_mem' hu hu' := by simpa using h.smul_add x hx e _ _ hu hu' 1 1
  zero_mem' := he
  smul_mem' a u hu := by simpa using h.smul_add x hx e u u hu hu a 0

/-- At a point of the corner `I` there is a projection onto the vectors along the member which
commutes with forgetting `I` and keeps these coordinates. -/
theorem exists_corner_projection (h : IsFaceFamily P U x₀ ε L) {x : A} (hx : x ∈ U)
    {e : Fin r → ℝ} (he : (e, 0) ∈ L x) {I : Finset (Fin r)}
    (hI : ∀ p ∈ I, p ∈ P ∧ e p = 0) :
    ∃ π : (Fin r → ℝ) →L[ℝ] h.tangentsAt hx he, (∀ v : h.tangentsAt hx he, π v = v) ∧
      (∀ y, (π (clearCoords I y) : Fin r → ℝ) = clearCoords I (π y)) ∧
      ∀ y, ∀ p ∈ I, (π y : Fin r → ℝ) p = y p := by
  set T := h.tangentsAt hx he
  have hclear : ∀ v ∈ T, clearCoords I v ∈ T := fun v hv ↦ by
    have := h.clearCoords_mem hx (z := (e, v)) hv fun p hp ↦
      ⟨(hI p hp).1, ((hI p hp).2.trans_lt h.pos)⟩
    rwa [show clearCoords I e = e from funext fun p ↦ by
      by_cases hp : p ∈ I <;> simp [hp, fun hp ↦ (hI p hp).2]] at this
  have hsub : ∀ y, y - clearCoords I y ∈ T := fun y ↦ by
    have hs : y - clearCoords I y = ∑ p ∈ I, y p • Pi.single p (1 : ℝ) := by
      ext q
      by_cases hq : q ∈ I <;> simp [hq, Pi.single_apply, Finset.sum_apply]
    rw [hs]
    refine Submodule.sum_mem _ fun p hp ↦ T.smul_mem _ ?_
    have h1 : (Function.update e p 0, Function.update (0 : Fin r → ℝ) p 1) ∈ L x :=
      h.collar x hx (e, 0) he p (hI p hp).1 ((hI p hp).2.trans_lt h.pos) 0 1 le_rfl h.pos
    rwa [show Function.update e p 0 = e from
      Function.update_eq_self_iff.2 (hI p hp).2.symm] at h1
  obtain ⟨Q, hQ⟩ := T.subtype.exists_leftInverse_of_injective T.ker_subtype
  let f : (Fin r → ℝ) →ₗ[ℝ] Fin r → ℝ :=
    (clearCoords I).toLinearMap ∘ₗ T.subtype ∘ₗ Q ∘ₗ (clearCoords I).toLinearMap +
      (LinearMap.id - (clearCoords I).toLinearMap)
  have hf : ∀ y, f y ∈ T := fun y ↦ T.add_mem (hclear _ (Q _).2) (hsub y)
  have hidem : ∀ y, clearCoords I (clearCoords I y) = clearCoords I y := fun y ↦ by
    ext p
    by_cases hp : p ∈ I <;> simp [hp]
  refine ⟨(f.codRestrict T hf).toContinuousLinearMap, fun v ↦ Subtype.ext ?_, fun y ↦ ?_,
    fun y p hp ↦ ?_⟩
  · have hQv : ((Q (clearCoords I v) : T) : Fin r → ℝ) = clearCoords I v :=
      congrArg Subtype.val (LinearMap.congr_fun hQ ⟨_, hclear _ v.2⟩ :)
    show clearCoords I (Q (clearCoords I v) : Fin r → ℝ) + ((v : Fin r → ℝ) - clearCoords I v) = _
    rw [hQv, hidem, add_sub_cancel]
  · show clearCoords I (Q (clearCoords I (clearCoords I y)) : Fin r → ℝ) +
      (clearCoords I y - clearCoords I (clearCoords I y)) =
      clearCoords I (clearCoords I (Q (clearCoords I y) : Fin r → ℝ) + (y - clearCoords I y))
    rw [map_add, map_sub, hidem y, hidem]
  · show (clearCoords I (Q (clearCoords I y) : Fin r → ℝ) + (y - clearCoords I y)) p = y p
    simp [hp]

/-- **The projection near a point.**  Near a point `e₀` of the member at `x₀` a smooth family of
maps into the members forgets on these the coordinates in `P` that vanish at `e₀`. -/
theorem exists_projection (h : IsFaceFamily P U x₀ ε L) {c : ℝ} (hc : 0 < c) {e₀ : Fin r → ℝ}
    (he₀ : (e₀, 0) ∈ L x₀) :
    ∃ (I : Finset (Fin r)) (W : Set (Fin r → ℝ)) (U' : Set A)
      (p : A → (Fin r → ℝ) → Fin r → ℝ), I ⊆ P ∧ IsOpen W ∧ e₀ ∈ W ∧ IsOpen U' ∧ x₀ ∈ U' ∧
      U' ⊆ U ∧ IsSmoothAlongFibres (fun q : (Fin r → ℝ) × A ↦ p q.2 q.1) (W ×ˢ U') ∧
      ∀ x ∈ U', (∀ y ∈ W, (p x y, 0) ∈ L x) ∧ ∀ z ∈ L x, z.1 ∈ W →
        (∀ q ∈ I, z.1 q < c) ∧
        (p x z.1, fderiv ℝ (p x) z.1 z.2) = (clearCoords I z.1, clearCoords I z.2) ∧
        (clearCoords I z.1, clearCoords I z.2) ∈ L x := by
  classical
  set I := P.filter fun p ↦ e₀ p = 0 with hIdef
  have hI : ∀ p ∈ I, p ∈ P ∧ e₀ p = 0 := fun p hp ↦ by simpa [hIdef] using hp
  set T := h.tangentsAt h.mem he₀
  obtain ⟨π, hπ, hπc, hπI⟩ : ∃ π : (Fin r → ℝ) →L[ℝ] T, (∀ v : T, π v = v) ∧
      (∀ y, (π (clearCoords I y) : Fin r → ℝ) = clearCoords I (π y)) ∧
      ∀ y, ∀ p ∈ I, (π y : Fin r → ℝ) p = y p := h.exists_corner_projection h.mem he₀ hI
  obtain ⟨D₁, Z, O, a, hD₁, hc₀, hZ, hZc, hO, hOe, hac, ha₀, hbase, hπZ, huniq⟩ :=
    (h.exists_chart e₀ he₀).exists_section h.isOpen h.mem he₀ (T := T) (fun _ ↦ Iff.rfl) π hπ
  set c₀ : T := π e₀
  have hpP : ∀ᶠ q : A × (Fin r → ℝ) in 𝓝 (x₀, e₀),
      (∀ p ∈ P, p ∉ I → 0 < q.2 p) ∧ ∀ p ∈ I, q.2 p < ε ∧ q.2 p < c := by
    have hcoord : ∀ p, ContinuousAt (fun q : A × (Fin r → ℝ) ↦ q.2 p) (x₀, e₀) := fun p ↦
      ((continuous_apply p).comp continuous_snd).continuousAt
    refine Eventually.and ((Finset.eventually_all _).2 fun p hp ↦ ?_)
      ((Finset.eventually_all _).2 fun p hp ↦ ((hcoord p).eventually
        (gt_mem_nhds ((hI p hp).2.trans_lt h.pos))).and ((hcoord p).eventually
        (gt_mem_nhds ((hI p hp).2.trans_lt hc))))
    by_cases hpI : p ∈ I
    · exact Eventually.of_forall fun _ h' ↦ absurd hpI h'
    · have hne : e₀ p ≠ 0 := fun he ↦ hpI (by simp [hIdef, hp, he])
      exact ((hcoord p).eventually (lt_mem_nhds
        (lt_of_le_of_ne (h.nonneg x₀ h.mem _ he₀ p hp) hne.symm))).mono fun _ h' _ ↦ h'
  obtain ⟨O', hO'p, hO', hO'e⟩ := eventually_nhds_iff.1 ((hO.eventually_mem hOe).and hpP)
  -- a ball of sections and the parameters
  obtain ⟨u₁, hu₁, v₁, hv₁, huv⟩ := mem_nhds_prod_iff.1 (inter_mem (hD₁.mem_nhds hc₀)
    (((continuous_snd.continuousAt).prodMk (hZ.continuousOn.continuousAt (hD₁.mem_nhds hc₀)))
      |>.preimage_mem_nhds (hO'.mem_nhds (hZc.symm ▸ hO'e))))
  obtain ⟨δ, hδ, hδu⟩ := Metric.mem_nhds_iff.1 hu₁
  have hclear₀ : clearCoords I e₀ = e₀ := funext fun p ↦ by
    by_cases hp : p ∈ I <;> simp [hp, fun hp ↦ (hI p hp).2]
  set L' : (Fin r → ℝ) →L[ℝ] T := π.comp (clearCoords I)
  obtain ⟨V₀, hV₀, W₀, hW₀, hVW⟩ := mem_nhds_prod_iff.1 (inter_mem (hO'.mem_nhds hO'e)
    ((continuous_fst.prodMk ((clearCoords I).continuous.comp continuous_snd)).continuousAt
      |>.preimage_mem_nhds (x := (x₀, e₀)) (t := O')
        (by simpa [hclear₀] using hO'.mem_nhds hO'e)))
  obtain ⟨W, hWsub, hW, heW⟩ := mem_nhds_iff.1 (inter_mem hW₀
    (L'.continuous.continuousAt.preimage_mem_nhds (x := e₀)
      (Metric.ball_mem_nhds (L' e₀) hδ)))
  obtain ⟨V, hVsub, hV, hxV⟩ := mem_nhds_iff.1 (inter_mem
    (inter_mem (inter_mem hv₁ hV₀) (h.isOpen.mem_nhds h.mem))
    (inter_mem ((continuousAt_id.prodMk hac).preimage_mem_nhds (t := O')
        (by simpa [ha₀] using hO'.mem_nhds hO'e))
      ((π.continuous.continuousAt.comp hac).preimage_mem_nhds
        (Metric.ball_mem_nhds (π (a x₀)) hδ))))
  set B : Set T := Metric.ball c₀ δ
  set K : Set T := B ∩ {v | ∀ p ∈ I, 0 ≤ (v : Fin r → ℝ) p}
  have hin : ∀ x ∈ V, ∀ v ∈ B, (v, x) ∈ D₁ ∧ (x, Z (v, x)) ∈ O' := fun x hx v hv ↦
    huv ⟨hδu hv, (hVsub hx).1.1.1⟩
  have hall : ∀ x ∈ V, ∀ v ∈ K, (Z (v, x), 0) ∈ L x := by
    intro x hx
    have hxU : x ∈ U := (hVsub hx).1.2
    have hK : IsPreconnected K := by
      refine ((convex_ball c₀ δ).inter ?_).isPreconnected
      intro v hv v' hv' a a' ha ha' _ p hp
      simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hv p hp)) (mul_nonneg ha' (hv' p hp))
    have hZx : ContinuousOn (fun v ↦ Z (v, x)) K := hZ.continuousOn.comp
      (Continuous.prodMk_left x).continuousOn fun v hv ↦ (hin x hx v hv.1).1
    set S : Set T := {v | (Z (v, x), 0) ∈ L x}
    have hloc : ∀ v ∈ K, ∀ᶠ v' in 𝓝[K] v, (v' ∈ S ↔ v ∈ S) := by
      intro v hv
      by_cases hvS : v ∈ S
      · obtain ⟨hvD, hvO⟩ := hin x hx v hv.1
        obtain ⟨m', φ, φ', hφ, hd, hrange, hφS⟩ := h.exists_param x hxU _ hvS
        obtain ⟨-, -, -, honto⟩ := huniq _ (hO'p _ hvO).1 hvS
        have hsurj : (π.comp φ').range = ⊤ := LinearMap.range_eq_top.2 fun v' ↦ by
          obtain ⟨u, hu, huv'⟩ := honto v'
          obtain ⟨w', hw'⟩ := hrange u hu
          exact ⟨w', (congrArg π hw').trans huv'⟩
        have hd' : HasStrictFDerivAt (fun w ↦ π (φ w)) (π.comp φ') 0 :=
          π.hasStrictFDerivAt.comp 0 hd
        have hev' : ∀ᶠ w in 𝓝 0, π (φ w) ∈ K → π (φ w) ∈ S := by
          filter_upwards [hφS, ((continuous_const.prodMk continuous_id).continuousAt.comp
            hd.continuousAt).preimage_mem_nhds
              (hO'.mem_nhds (show (x, φ 0) ∈ O' from hφ ▸ hvO))] with w hw hwO hwK
          obtain ⟨-, hpos, -⟩ := hO'p _ hwO
          have hm : (φ w, 0) ∈ L x := hw fun p hp ↦ by
            by_cases hpI : p ∈ I
            · rw [← hπI (φ w) p hpI]
              exact hwK.2 p hpI
            · exact (hpos p hp hpI).le
          show (Z (π (φ w), x), 0) ∈ L x
          rwa [(huniq (x, φ w) (hO'p _ hwO).1 hm).2.1]
        have hnhds := HasStrictFDerivAt.map_nhds_eq_of_surj hd' hsurj
        rw [hφ, hπZ _ hvD] at hnhds
        have h4 : ∀ᶠ v' in 𝓝 v, v' ∈ K → v' ∈ S := by
          rw [← hnhds]
          exact eventually_map.2 hev'
        filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with v' h' h''
        exact iff_of_true (h' h'') hvS
      · filter_upwards [(hZx v hv).preimage_mem_nhdsWithin
          ((h.isClosed x hxU).isOpen_compl.mem_nhds hvS)] with v' hv'
        exact iff_of_false hv' hvS
    have hbL := hbase x hxU
    have hbK : π (a x) ∈ K := by
      refine ⟨?_, fun p hp ↦ ?_⟩
      · have hb : π (a x) ∈ Metric.ball (π (a x₀)) δ := (hVsub hx).2.2
        rwa [ha₀] at hb
      · rw [hπI _ p hp]
        exact h.nonneg x hxU _ hbL p (hI p hp).1
    have hbS : π (a x) ∈ S := by
      show (Z (π (a x), x), 0) ∈ L x
      rwa [(huniq (x, a x) (hO'p _ (hVsub hx).2.1).1 hbL).2.1]
    intro v hv
    have := Subtype.preconnectedSpace hK
    have hcst : IsLocallyConstant fun v : K ↦ ((v : T) ∈ S) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun v ↦
        (eventually_nhds_subtype_iff K v fun v' ↦ (v' ∈ S) = ((v : T) ∈ S)).2
          ((hloc v v.2).mono fun _ h' ↦ propext h')
    exact (iff_of_eq (hcst.apply_eq_of_preconnectedSpace ⟨v, hv⟩ ⟨_, hbK⟩)).2 hbS
  refine ⟨I, W, V, fun x y ↦ Z (L' y, x), Finset.filter_subset _ _, hW, heW, hV, hxV,
    fun x hx ↦ (hVsub hx).1.2, (hZ.comp_right hD₁ L').mono fun q hq ↦ ?_,
    fun x hx ↦ ⟨fun y hy ↦ hall x hx _ ?_, fun z hz hzW ↦ ?_⟩⟩
  · have hb := (hWsub hq.1).2
    rw [mem_preimage, show L' e₀ = c₀ by simp [L', hclear₀, c₀]] at hb
    exact (hin _ hq.2 _ hb).1
  · have hb := (hWsub hy).2
    rw [mem_preimage, show L' e₀ = c₀ by simp [L', hclear₀, c₀]] at hb
    exact ⟨hb, fun p hp ↦ by simp [L', hπI _ p hp, hp]⟩
  · obtain ⟨hzO, hzO'⟩ := hVW (show (x, z.1) ∈ V₀ ×ˢ W₀ from ⟨(hVsub hx).1.1.2, (hWsub hzW).1⟩)
    obtain ⟨-, -, hlt⟩ := hO'p (x, z.1) hzO
    have hmem := h.clearCoords_mem (hVsub hx).1.2 hz fun p hp ↦ ⟨(hI p hp).1, (hlt p hp).1⟩
    obtain ⟨hD, hZz, hdZ, -⟩ := huniq (x, clearCoords I z.1) (hO'p _ hzO').1
      (h.zero_mem x (hVsub hx).1.2 _ hmem)
    refine ⟨fun p hp ↦ (hlt p hp).2, Prod.ext hZz ?_, hmem⟩
    have hd : HasFDerivAt (fun y ↦ Z (L' y, x)) ((fibreDeriv Z (L' z.1, x)).comp L') z.1 :=
      HasFDerivAt.comp (g := fun v ↦ Z (v, x)) z.1 (hZ.hasFDerivAt (show (L' z.1, x) ∈ D₁ from hD))
        L'.hasFDerivAt
    show fderiv ℝ (fun y ↦ Z (L' y, x)) z.1 z.2 = _
    rw [hd.fderiv]
    exact hdZ _ hmem

/-- **Projections near a member.**  Near the member at `x₀` the coordinates are covered by
finitely many open sets with smooth families of projections which on the members forget
coordinates in `P` less than `c`, and cut-off functions which sum to one near the members. -/
theorem exists_projections (h : IsFaceFamily P U x₀ ε L) {c : ℝ} (hc : 0 < c) :
    ∃ (U' : Set A) (T : Type) (_ : Fintype T) (W : T → Set (Fin r → ℝ))
      (θ : T → (Fin r → ℝ) → ℝ) (I : T → Finset (Fin r))
      (p : T → A → (Fin r → ℝ) → Fin r → ℝ), IsOpen U' ∧ x₀ ∈ U' ∧
      (∀ t, I t ⊆ P ∧ IsOpen (W t) ∧ ContDiff ℝ ∞ (θ t) ∧ tsupport (θ t) ⊆ W t ∧
        IsSmoothAlongFibres (fun q : (Fin r → ℝ) × A ↦ p t q.2 q.1) (W t ×ˢ U')) ∧
      ∀ x ∈ U', (∀ t, ∀ y ∈ W t, (p t x y, 0) ∈ L x) ∧ ∀ z ∈ L x,
        (∀ᶠ y' in 𝓝 z.1, ∑ t, θ t y' = 1) ∧ ∀ t, z.1 ∈ W t →
          (∀ q ∈ I t, z.1 q < c) ∧
          (p t x z.1, fderiv ℝ (p t x) z.1 z.2) =
            (clearCoords (I t) z.1, clearCoords (I t) z.2) ∧
          (clearCoords (I t) z.1, clearCoords (I t) z.2) ∈ L x := by
  classical
  choose! I W U₁ p hIP hW heW hU₁ hxU₁ hU₁U hp hprop using
    fun e (he : (e, (0 : Fin r → ℝ)) ∈ L x₀) ↦ h.exists_projection hc he
  obtain ⟨s, hs⟩ := h.isCompact.elim_finite_subcover
    (fun e : {e | (e, (0 : Fin r → ℝ)) ∈ L x₀} ↦ W e) (fun e ↦ hW e e.2)
    fun e he ↦ mem_iUnion.2 ⟨⟨e, he⟩, heW e he⟩
  let idx : Fin s.card → Fin r → ℝ := fun t ↦ ((s.equivFin.symm t).1 : Fin r → ℝ)
  have hidx : ∀ t, (idx t, 0) ∈ L x₀ := fun t ↦ (s.equivFin.symm t).1.2
  have hcov : {e | (e, (0 : Fin r → ℝ)) ∈ L x₀} ⊆ ⋃ t, W (idx t) := fun e he ↦ by
    obtain ⟨e', he's, hee'⟩ := mem_iUnion₂.1 (hs he)
    exact mem_iUnion.2 ⟨s.equivFin ⟨e', he's⟩, by simpa [idx] using hee'⟩
  obtain ⟨K, hK, hSK, hKW⟩ := exists_compact_between h.isCompact
    (isOpen_iUnion fun t ↦ hW _ (hidx t)) hcov
  obtain ⟨θ, hθ, -, hsupp, hsum⟩ :=
    exists_bumps_sum_eq_one hK (fun t ↦ hW _ (hidx t)) hKW
  obtain ⟨U₂, hU₂, hU₂o, hxU₂⟩ := eventually_nhds_iff.1
    (h.eventually_subset _ isOpen_interior hSK)
  refine ⟨(U₂ ∩ U) ∩ ⋂ t, U₁ (idx t), Fin s.card, inferInstance, fun t ↦ W (idx t), θ,
    fun t ↦ I (idx t), fun t ↦ p (idx t), (hU₂o.inter h.isOpen).inter
      (isOpen_iInter_of_finite fun t ↦ hU₁ _ (hidx t)), ⟨⟨hxU₂, h.mem⟩,
        mem_iInter.2 fun t ↦ hxU₁ _ (hidx t)⟩, fun t ↦
    ⟨hIP _ (hidx t), hW _ (hidx t), hθ t, (hsupp t).2, (hp _ (hidx t)).mono
      (prod_mono subset_rfl (inter_subset_right.trans (iInter_subset _ t)))⟩,
    fun x hx ↦ ⟨fun t y hy ↦ (hprop _ (hidx t) x (mem_iInter.1 hx.2 t)).1 y hy,
      fun z hz ↦ ⟨?_, fun t ht ↦ (hprop _ (hidx t) x (mem_iInter.1 hx.2 t)).2 z hz ht⟩⟩⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 (hU₂ x hx.1.1 (h.zero_mem x hx.1.2 z hz))] with y hy
  exact hsum y hy

end IsFaceFamily

end CobordismSingularities.Structured.Excision
