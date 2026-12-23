/-
Sections of a coned complex over a map into a hyperbolic manifold.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.ConedLift
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Sections over a coned complex

A map of the simplices off the cone vertices into a hyperbolic manifold lifts simplex by simplex
from chosen lifts of the vertices.  If the edges move the base point by at most `D` and each cone
vertex has a connected link over its horoball, through a vertex whose horoball is known, then the
sections, the orbit points at the vertices and the cusps at the cone vertices are a coned lift
whose displacements are at most `(n + 2) D`.

## Main results

* `LowDimensionalTopology.Tower.exists_conedLift`: the lift.
* `LowDimensionalTopology.Tower.lorentzRep_cuspVector_of_translation`: translations fix their null vector.
-/

open Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten Set AbstractSimplicialComplex
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A translation in a coordinate fixes the null vector of the coordinate. -/
theorem lorentzRep_cuspVector_of_translation {η : UpperHalfSpace ≃ᵢ UpperHalfSpace} {g : SL(2, ℂ)}
    {b : ℂ} (hη : ∀ p, η (g • p) = g • UpperHalfSpace.mk (p.z + b) p.t p.t_pos) :
    lorentzRep η (cuspVector g) = cuspVector g := by
  have key : ∀ t : ℝ, ∀ ht : 0 < t,
      lorentzRep η (lorentzRep (moebius g) (toHyperboloid (UpperHalfSpace.mk 0 t ht))) =
        lorentzRep (moebius g) (toHyperboloid (UpperHalfSpace.mk b t ht)) := fun t ht => by
    rw [lorentzRep_toHyperboloid, lorentzRep_toHyperboloid, lorentzRep_toHyperboloid]
    refine congrArg toHyperboloid ((hη _).trans ?_)
    simp only [mk_z, mk_t, zero_add]
    rfl
  have hcomb : ∀ z : ℂ, (![1, 0, 0, 1] : Fin 4 → ℝ) =
      (4 / 3 : ℝ) • toHyperboloid (UpperHalfSpace.mk z 2 two_pos) -
        (2 / 3 : ℝ) • toHyperboloid (UpperHalfSpace.mk z 1 one_pos) := fun z => by
    funext i
    fin_cases i <;> simp [toHyperboloid] <;> ring
  conv_lhs => rw [cuspVector, hcomb 0]
  rw [map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, key, key, ← map_smul, ← map_smul,
    ← map_sub, ← hcomb b, cuspVector]

universe u

variable {X : Type u} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}

/-- Translates of horoballs that meet belong to one cusp and have one null vector. -/
theorem eq_and_lorentzRep_cuspVector (C : CuspSystem S k) {i i' : Fin k} {δ δ' : S.Γ}
    {p : UpperHalfSpace} (hp : p ∈ δ.1 '' highPart (C.g i) 1)
    (hp' : p ∈ δ'.1 '' highPart (C.g i') 1) :
    i = i' ∧ lorentzRep δ.1 (cuspVector (C.g i)) = lorentzRep δ'.1 (cuspVector (C.g i')) := by
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨y, hy, hyx⟩ := hp'
  obtain ⟨rfl, hcl⟩ := C.eq_of_meet i i' _ (δ'⁻¹ * δ : S.Γ).2
    ⟨y, ⟨x, hx, by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, IsometryEquiv.mul_apply, ← hyx]
      exact δ'.1.symm_apply_apply y⟩, hy⟩
  obtain ⟨b, hb⟩ := exists_translation_of_mem_closure (C.apply_m i) (C.apply_l i) hcl
  refine ⟨rfl, ?_⟩
  have h := lorentzRep_cuspVector_of_translation hb
  rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv] at h
  exact (congrArg (lorentzRep δ'.1) h).symm.trans (by
    show lorentzRep δ'.1 ((lorentzRep δ'.1).symm (lorentzRep δ.1 (cuspVector (C.g i)))) = _
    exact (lorentzRep δ'.1).apply_symm_apply _) |>.symm

/-- A connected set over one cusp that enters a translate of its horoball stays there. -/
theorem subset_translate_of_isPreconnected (C : CuspSystem S k) {i : Fin k} {δ : S.Γ}
    {U : Set UpperHalfSpace} (hU : IsPreconnected U)
    (hUm : ∀ p ∈ U, S.proj p ∈ S.proj '' highPart (C.g i) 1) {p : UpperHalfSpace} (hp : p ∈ U)
    (hpδ : p ∈ δ.1 '' highPart (C.g i) 1) : U ⊆ δ.1 '' highPart (C.g i) 1 := by
  have hcov : U ⊆ ⋃ v : Fin k × S.Γ, v.2.1 '' highPart (C.g v.1) 1 := fun x hx => by
    rw [← C.preimage_cuspRegion]
    exact mem_iUnion.2 ⟨i, hUm x hx⟩
  obtain ⟨v, hv⟩ := hU.exists_subset_of_subset_iUnion ⟨p, hp⟩
    (fun v => v.2.1.toHomeomorph.isOpenMap _ (isOpen_highPart (C.g v.1) 1))
    (C.eq_or_disjoint le_rfl) hcov
  rcases C.eq_or_disjoint le_rfl v (i, δ) with h | h
  · exact hv.trans h.subset
  · exact absurd hpδ (disjoint_left.1 h (hv hp))

variable {C : CuspSystem S k} {q₀ : UpperHalfSpace} {n : ℕ}
  {K : AbstractSimplicialComplex (Fin n)} {A : Finset (Fin n)} {a : Fin k → Fin n}
  {j : (Fin n → ℝ) → X}

/-- A simplex lifts from every point over its vertex. -/
theorem exists_coneSection (hj : ∀ s ∈ K.faces, Disjoint s A → ContinuousOn j (closedFace s))
    {s : Finset (Fin n)} (hs : s ∈ K.faces) (hd : Disjoint s A) {v : Fin n} (hv : v ∈ s)
    {p : UpperHalfSpace} (hp : S.proj p = j (Pi.single v 1)) :
    ∃ σ : (Fin n → ℝ) → UpperHalfSpace, ContinuousOn σ (closedFace s) ∧
      (∀ x ∈ closedFace s, S.proj (σ x) = j x) ∧ σ (Pi.single v 1) = p := by
  classical
  have hconv := convex_closedFace (ι := Fin n) s
  have hv' : Pi.single v (1 : ℝ) ∈ closedFace s := single_mem_closedFace hv
  have := hconv.locallyPathConnectedSpace
  have := hconv.contractibleSpace ⟨_, hv'⟩
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := S.proj_isCoveringMap.existsUnique_continuousMap_lifts
    (⟨fun x => j x.1, (hj s hs hd).domRestrict⟩ : C(closedFace s, X)) ⟨_, hv'⟩ p hp
  refine ⟨fun x => if hx : x ∈ closedFace s then L ⟨x, hx⟩ else p, ?_, fun x hx => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact L.continuous.congr fun x => by simp [Set.domRestrict, x.2]
  · simp only [dif_pos hx]
    exact congrFun hL ⟨x, hx⟩
  · simp only [dif_pos hv']
    exact hL0

/-- Sections over a common face differ by one element. -/
theorem exists_element {u : Finset (Fin n)} (hu : u.Nonempty)
    {f f' : (Fin n → ℝ) → UpperHalfSpace} (hf : ContinuousOn f (closedFace u))
    (hf' : ContinuousOn f' (closedFace u))
    (he : ∀ x ∈ closedFace u, S.proj (f x) = S.proj (f' x)) :
    ∃ γ : S.Γ, ∀ x ∈ closedFace u, f x = γ.1 (f' x) := by
  obtain ⟨i, hi⟩ := hu
  have hi' : Pi.single i (1 : ℝ) ∈ closedFace u := single_mem_closedFace hi
  obtain ⟨γ, hγ, hγe⟩ := S.proj_eq_iff_exists_mem.1 (he _ hi').symm
  refine ⟨⟨γ, hγ⟩, fun x hx => ?_⟩
  have : PreconnectedSpace (closedFace u) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedFace u).isPreconnected
  exact congrFun (S.proj_isCoveringMap.eq_of_comp_eq hf.domRestrict (γ.continuous.comp
      hf'.domRestrict)
    (funext fun y => (he y.1 y.2).trans (S.proj_apply_of_mem hγ _).symm) ⟨_, hi'⟩ hγe.symm) ⟨x, hx⟩

/-- Points named along the edges of a connected link are near the first. -/
theorem exists_translate_of_link (hj : ∀ s ∈ K.faces, Disjoint s A → ContinuousOn j (closedFace s))
    (x : Fin n → UpperHalfSpace) (hx : ∀ v ∉ A, S.proj (x v) = j (Pi.single v 1)) {D : ℝ}
    (hD : 0 ≤ D)
    (hedge : ∀ s ∈ K.faces, Disjoint s A → ∀ f : (Fin n → ℝ) → UpperHalfSpace,
      ContinuousOn f (closedFace s) → (∀ y ∈ closedFace s, S.proj (f y) = j y) → ∀ v ∈ s, ∀ w ∈ s,
        ∀ d : S.Γ, f (Pi.single v 1) = x v → f (Pi.single w 1) = d.1 (x w) →
          dist (d.1 q₀) q₀ ≤ D)
    (c : Fin k)
    (hregion : ∀ s ∈ K.faces, Disjoint s A → insert (a c) s ∈ K.faces →
      MapsTo j (closedFace s) (S.proj '' highPart (C.g c) 1))
    (hconn : IsPreconnected
      (⋃ s ∈ {s | s ∈ K.faces ∧ Disjoint s A ∧ insert (a c) s ∈ K.faces}, closedFace s))
    {r : Fin n} (hr : r ∉ A) (hrc : insert (a c) {r} ∈ K.faces) {δ₀ : S.Γ}
    (hroot : x r ∈ δ₀.1 '' highPart (C.g c) 1) (hδ₀ : dist (δ₀.1 q₀) q₀ ≤ D) {v : Fin n}
    (hv : v ∉ A) (hvc : insert (a c) {v} ∈ K.faces) :
    ∃ δ : S.Γ, x v ∈ δ.1 '' highPart (C.g c) 1 ∧ dist (δ.1 q₀) q₀ ≤ (n + 1) * D := by
  classical
  let G : SimpleGraph (Fin n) := SimpleGraph.fromRel fun v w =>
    ∃ s ∈ K.faces, Disjoint s A ∧ insert (a c) s ∈ K.faces ∧ v ∈ s ∧ w ∈ s
  have hadj : ∀ {s}, s ∈ K.faces → Disjoint s A → insert (a c) s ∈ K.faces → ∀ v ∈ s, ∀ w ∈ s,
      G.Reachable v w := fun hs hd hi v hv w hw => by
    rcases eq_or_ne v w with rfl | hne
    · rfl
    · exact SimpleGraph.Adj.reachable
        ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl ⟨_, hs, hd, hi, hv, hw⟩⟩)
  have hreach : G.Reachable r v := by
    by_contra hnot
    let U := {s : Finset (Fin n) | (s ∈ K.faces ∧ Disjoint s A ∧ insert (a c) s ∈ K.faces) ∧
      ∀ w ∈ s, G.Reachable r w}
    let W := {s : Finset (Fin n) | (s ∈ K.faces ∧ Disjoint s A ∧ insert (a c) s ∈ K.faces) ∧
      ∀ w ∈ s, ¬G.Reachable r w}
    have hclosed : ∀ V : Set (Finset (Fin n)), IsClosed (⋃ s ∈ V, closedFace s) := fun V =>
      V.toFinite.isClosed_biUnion fun s _ => isClosed_closedFace s
    have hsub : (⋃ s ∈ {s | s ∈ K.faces ∧ Disjoint s A ∧ insert (a c) s ∈ K.faces},
        closedFace s) ⊆ (⋃ s ∈ U, closedFace s) ∪ ⋃ s ∈ W, closedFace s := by
      refine iUnion₂_subset fun s hs y hy => ?_
      by_cases h : ∃ w ∈ s, G.Reachable r w
      · obtain ⟨w, hw, hrw⟩ := h
        exact Or.inl (mem_biUnion (x := s)
          ⟨hs, fun w' hw' => hrw.trans (hadj hs.1 hs.2.1 hs.2.2 w hw w' hw')⟩ hy)
      · exact Or.inr (mem_biUnion (x := s) ⟨hs, fun w hw hrw => h ⟨w, hw, hrw⟩⟩ hy)
    have hmem : ∀ w, w ∉ A → insert (a c) {w} ∈ K.faces →
        ({w} : Finset (Fin n)) ∈ {s | s ∈ K.faces ∧ Disjoint s A ∧ insert (a c) s ∈ K.faces} :=
      fun w hw hwc => ⟨K.singleton_mem w, Finset.disjoint_singleton_left.2 hw, hwc⟩
    have hsingle : ∀ w : Fin n, Pi.single w (1 : ℝ) ∈ closedFace ({w} : Finset (Fin n)) :=
      fun w => single_mem_closedFace (Finset.mem_singleton_self w)
    obtain ⟨y, -, hyU, hyW⟩ := isPreconnected_closed_iff.1 hconn _ _ (hclosed U) (hclosed W) hsub
      ⟨Pi.single r 1, mem_biUnion (hmem r hr hrc) (hsingle r),
        mem_biUnion (x := ({r} : Finset (Fin n))) ⟨hmem r hr hrc, fun w hw => by
          rw [Finset.mem_singleton.1 hw]⟩ (hsingle r)⟩
      ⟨Pi.single v 1, mem_biUnion (hmem v hv hvc) (hsingle v),
        mem_biUnion (x := ({v} : Finset (Fin n))) ⟨hmem v hv hvc, fun w hw => by
          rw [Finset.mem_singleton.1 hw]; exact hnot⟩ (hsingle v)⟩
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hyU
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hyW
    obtain ⟨w, hw⟩ : ∃ w, y w ≠ 0 := by
      by_contra! h
      simpa [h] using hys.1.2
    exact ht.2 w (mem_of_mem_closedFace_of_ne_zero hyt hw)
      (hs.2 w (mem_of_mem_closedFace_of_ne_zero hys hw))
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  have hlen : p.length < n := lt_of_lt_of_eq hp.length_lt (Fintype.card_fin n)
  suffices key : ∀ {v w : Fin n} (p : G.Walk v w) (δ : S.Γ), x v ∈ δ.1 '' highPart (C.g c) 1 →
      ∃ δ' : S.Γ, x w ∈ δ'.1 '' highPart (C.g c) 1 ∧
        dist (δ'.1 q₀) q₀ ≤ dist (δ.1 q₀) q₀ + p.length * D by
    obtain ⟨δ', hδ', hle⟩ := key p δ₀ hroot
    refine ⟨δ', hδ', hle.trans ?_⟩
    nlinarith [(Nat.cast_le (α := ℝ)).2 hlen.le]
  intro v w p
  induction p with
  | nil => exact fun δ h => ⟨δ, h, by simp⟩
  | @cons v w z h p ih =>
    intro δ hδ
    obtain ⟨-, h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
    obtain ⟨s, hs, hd, hi, hvs, hws⟩ :
        ∃ s ∈ K.faces, Disjoint s A ∧ insert (a c) s ∈ K.faces ∧ v ∈ s ∧ w ∈ s := by
      rcases h with h | ⟨s, h1, h2, h3, h4, h5⟩
      exacts [h, ⟨s, h1, h2, h3, h5, h4⟩]
    have hnA : ∀ {i}, i ∈ s → i ∉ A := fun hi' hiA => Finset.disjoint_left.1 hd hi' hiA
    obtain ⟨f, hfc, hfp, hfv⟩ := exists_coneSection hj hs hd hvs (hx v (hnA hvs))
    have hw' : Pi.single w (1 : ℝ) ∈ closedFace s := single_mem_closedFace hws
    obtain ⟨d, hdm, hde⟩ :=
      S.proj_eq_iff_exists_mem.1 ((hx w (hnA hws)).trans (hfp _ hw').symm)
    have hU := subset_translate_of_isPreconnected C
      ((convex_closedFace s).isPreconnected.image f hfc)
      (by rintro _ ⟨y, hy, rfl⟩; rw [hfp y hy]; exact hregion s hs hd hi hy)
      ⟨_, single_mem_closedFace hvs, hfv⟩ hδ
    obtain ⟨y, hy, hye⟩ := hU ⟨_, hw', rfl⟩
    obtain ⟨δ', hδ', hle⟩ := ih ((⟨d, hdm⟩ : S.Γ)⁻¹ * δ) ⟨y, hy, by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, IsometryEquiv.mul_apply, hye, ← hde]
      exact d.symm_apply_apply _⟩
    refine ⟨δ', hδ', hle.trans ?_⟩
    have hb := hedge s hs hd f hfc hfp v hvs w hws ⟨d, hdm⟩ hfv hde.symm
    have htri : dist (((⟨d, hdm⟩ : S.Γ)⁻¹ * δ).1 q₀) q₀ ≤ dist (δ.1 q₀) q₀ + dist (d q₀) q₀ := by
      have he : dist (((⟨d, hdm⟩ : S.Γ)⁻¹ * δ).1 q₀) q₀ = dist (δ.1 q₀) (d q₀) := by
        rw [← d.dist_eq, Subgroup.coe_mul, Subgroup.coe_inv, IsometryEquiv.mul_apply,
          IsometryEquiv.apply_inv_self]
      rw [he]
      exact (dist_triangle _ q₀ _).trans_eq (by rw [dist_comm (d q₀)])
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- **Sections of a coned complex.** -/
theorem exists_conedLift (hA : A = Finset.univ.image a) (ha : Function.Injective a)
    (hcard : ∀ s ∈ K.faces, (s ∩ A).card ≤ 1)
    (hj : ∀ s ∈ K.faces, Disjoint s A → ContinuousOn j (closedFace s))
    (x : Fin n → UpperHalfSpace) (hx : ∀ v ∉ A, S.proj (x v) = j (Pi.single v 1)) {D : ℝ}
    (hD : 0 ≤ D)
    (hedge : ∀ s ∈ K.faces, Disjoint s A → ∀ f : (Fin n → ℝ) → UpperHalfSpace,
      ContinuousOn f (closedFace s) → (∀ y ∈ closedFace s, S.proj (f y) = j y) → ∀ v ∈ s, ∀ w ∈ s,
        ∀ d : S.Γ, f (Pi.single v 1) = x v → f (Pi.single w 1) = d.1 (x w) →
          dist (d.1 q₀) q₀ ≤ D)
    (hregion : ∀ c, ∀ s ∈ K.faces, Disjoint s A → insert (a c) s ∈ K.faces →
      MapsTo j (closedFace s) (S.proj '' highPart (C.g c) 1))
    (hconn : ∀ c, IsPreconnected
      (⋃ s ∈ {s | s ∈ K.faces ∧ Disjoint s A ∧ insert (a c) s ∈ K.faces}, closedFace s))
    (r : Fin k → Fin n) (hr : ∀ c, r c ∉ A ∧ insert (a c) {r c} ∈ K.faces) (δ₀ : Fin k → S.Γ)
    (hroot : ∀ c, x (r c) ∈ (δ₀ c).1 '' highPart (C.g c) 1)
    (hδ₀ : ∀ c, dist ((δ₀ c).1 q₀) q₀ ≤ D) :
    ∃ (σ : Finset (Fin n) → (Fin n → ℝ) → UpperHalfSpace)
      (z : Finset (Fin n) → Fin n → Fin 4 → ℝ),
      IsConedLift C q₀ ((n + 2) * D) K A a j σ z ∧
      ∀ v ∉ A, σ {v} (Pi.single v 1) = x v := by
  classical
  have hnA : ∀ {s : Finset (Fin n)}, Disjoint s A → ∀ {i}, i ∈ s → i ∉ A :=
    fun {_} hd {_} hi hiA => Finset.disjoint_left.1 hd hi hiA
  -- the least vertex and the section from it
  have hsec : ∀ s : Finset (Fin n), ∃ f : (Fin n → ℝ) → UpperHalfSpace,
      s ∈ K.faces → Disjoint s A → ∃ v, v ∈ s ∧ ContinuousOn f (closedFace s) ∧
        (∀ y ∈ closedFace s, S.proj (f y) = j y) ∧ f (Pi.single v 1) = x v := by
    intro s
    by_cases h : s ∈ K.faces ∧ Disjoint s A
    · obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces h.1).1
      obtain ⟨f, hf⟩ := exists_coneSection hj h.1 h.2 hv (hx v (hnA h.2 hv))
      exact ⟨f, fun _ _ => ⟨v, hv, hf⟩⟩
    · exact ⟨fun _ => q₀, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose f hsec using hsec
  have hel : ∀ (s : Finset (Fin n)) (i : Fin n), ∃ d : S.Γ,
      s ∈ K.faces → Disjoint s A → i ∈ s → f s (Pi.single i 1) = d.1 (x i) := by
    intro s i
    by_cases h : s ∈ K.faces ∧ Disjoint s A ∧ i ∈ s
    · obtain ⟨d, hd, hde⟩ := S.proj_eq_iff_exists_mem.1 ((hx i (hnA h.2.1 h.2.2)).trans
        ((hsec s h.1 h.2.1).choose_spec.2.2.1 _ (single_mem_closedFace h.2.2)).symm)
      exact ⟨⟨d, hd⟩, fun _ _ _ => hde.symm⟩
    · exact ⟨1, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose d hd using hel
  have hcu : ∀ (s : Finset (Fin n)) (c : Fin k), ∃ δ : S.Γ, s ∈ K.faces → Disjoint s A →
      insert (a c) s ∈ K.faces → MapsTo (f s) (closedFace s) (δ.1 '' highPart (C.g c) 1) ∧
        dist (δ.1 q₀) q₀ ≤ (n + 1) * D := by
    intro s c
    by_cases h : s ∈ K.faces ∧ Disjoint s A ∧ insert (a c) s ∈ K.faces
    · obtain ⟨b, hb, hfc, hfp, hfb⟩ := hsec s h.1 h.2.1
      obtain ⟨δ, hδ, hle⟩ := exists_translate_of_link hj x hx hD hedge c (hregion c) (hconn c)
        (hr c).1 (hr c).2 (hroot c) (hδ₀ c) (hnA h.2.1 hb)
        ((K.isRelLowerSet_faces h.2.2).2 (Finset.insert_subset_insert _
            (Finset.singleton_subset_iff.2 hb))
          (Finset.insert_nonempty _ _))
      exact ⟨δ, fun _ _ _ => ⟨fun y hy => subset_translate_of_isPreconnected C
        ((convex_closedFace s).isPreconnected.image _ hfc)
        (by rintro _ ⟨y, hy, rfl⟩; rw [hfp y hy]; exact hregion c s h.1 h.2.1 h.2.2 hy)
        ⟨_, single_mem_closedFace hb, hfb⟩ hδ (mem_image_of_mem _ hy), hle⟩⟩
    · exact ⟨1, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose δ hδ using hcu
  let δ' : Finset (Fin n) → Fin k → S.Γ :=
    fun s c => if (s \ A).Nonempty then δ (s \ A) c else 1
  let z : Finset (Fin n) → Fin n → Fin 4 → ℝ := fun s i =>
    if h : ∃ c, a c = i then lorentzRep (δ' s h.choose).1 (cuspVector (C.g h.choose))
    else toHyperboloid ((d (s \ A) i).1 q₀)
  have hzv : ∀ s i, i ∉ A → z s i = toHyperboloid ((d (s \ A) i).1 q₀) := fun s i hi => by
    simp only [z]
    rw [dif_neg]
    rintro ⟨c, rfl⟩
    exact hi (hA ▸ Finset.mem_image_of_mem a (Finset.mem_univ c))
  have hzc : ∀ s c, z s (a c) = lorentzRep (δ' s c).1 (cuspVector (C.g c)) := fun s c => by
    have h : ∃ c', a c' = a c := ⟨c, rfl⟩
    simp only [z, dif_pos h]
    rw [ha h.choose_spec]
  have hoff : ∀ {s}, s ∈ K.faces → (s \ A).Nonempty →
      s \ A ∈ K.faces ∧ Disjoint (s \ A) A := fun hs hne =>
    ⟨(K.isRelLowerSet_faces hs).2 Finset.sdiff_subset hne, Finset.sdiff_disjoint⟩
  have hins : ∀ {s : Finset (Fin n)} {c}, s ∈ K.faces → a c ∈ s →
      insert (a c) (s \ A) ∈ K.faces := fun hs hc =>
    (K.isRelLowerSet_faces hs).2 (Finset.insert_subset hc Finset.sdiff_subset)
        (Finset.insert_nonempty _ _)
  have hdist : ∀ {s}, s ∈ K.faces → Disjoint s A → ∀ i ∈ s, dist ((d s i).1 q₀) q₀ ≤ D :=
    fun hs hdis i hi => by
      obtain ⟨b, hb, hfc, hfp, hfb⟩ := hsec _ hs hdis
      exact hedge _ hs hdis _ hfc hfp b hb i hi _ hfb (hd _ i hs hdis hi)
  -- freeness at a vertex
  have huniq : ∀ {γ γ' : S.Γ} (p : UpperHalfSpace), γ.1 p = γ'.1 p → γ = γ' := by
    intro γ γ' p h
    refine (inv_mul_eq_one.1 (Subtype.ext (S.free _ (γ'⁻¹ * γ).2 p ?_))).symm
    rw [Subgroup.coe_mul, Subgroup.coe_inv, IsometryEquiv.mul_apply, h]
    exact γ'.1.symm_apply_apply _
  -- the elements of the faces
  have hface : ∀ {s u : Finset (Fin n)}, s ∈ K.faces → Disjoint s A → u ⊆ s → u.Nonempty →
      ∃ γ : S.Γ, (∀ y ∈ closedFace u, f s y = γ.1 (f u y)) ∧ ∀ i ∈ u, d s i = γ * d u i := by
    intro s u hs hdis hus hu
    have hu' := (K.isRelLowerSet_faces hs).2 hus hu
    have hdu := Disjoint.mono_left hus hdis
    obtain ⟨γ, hγ⟩ := exists_element (S := S) hu
      ((hsec s hs hdis).choose_spec.2.1.mono (closedFace_mono hus)) (hsec u hu'
          hdu).choose_spec.2.1 fun y hy =>
        ((hsec s hs hdis).choose_spec.2.2.1 y (closedFace_mono hus hy)).trans ((hsec u hu'
            hdu).choose_spec.2.2.1 y hy).symm
    refine ⟨γ, hγ, fun i hi => huniq (x i) ?_⟩
    rw [← hd s i hs hdis (hus hi), hγ _ (single_mem_closedFace hi), hd u i hu' hdu hi,
      Subgroup.coe_mul]
    rfl
  refine ⟨f, z, ⟨hA, ha, hcard, fun s hs hdis => (hsec s hs hdis).choose_spec.2.1,
    fun s hs hdis => (hsec s hs hdis).choose_spec.2.2.1, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro s hs i hi hiA
    have hne : (s \ A).Nonempty := ⟨i, Finset.mem_sdiff.2 ⟨hi, hiA⟩⟩
    refine ⟨_, hzv s i hiA, (hdist (hoff hs hne).1 (hoff hs hne).2 i
      (Finset.mem_sdiff.2 ⟨hi, hiA⟩)).trans ?_⟩
    nlinarith [(Nat.cast_nonneg (α := ℝ) n)]
  · intro s hs c hc
    refine ⟨_, hzc s c, ?_⟩
    simp only [δ']
    split_ifs with hne
    · refine (hδ _ c (hoff hs hne).1 (hoff hs hne).2 (hins hs hc)).2.trans ?_
      nlinarith
    · rw [show ((1 : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) = 1 from rfl, IsometryEquiv.coe_one,
        id, dist_self]
      positivity
  · intro s hs u hus hu
    by_cases hne : (u \ A).Nonempty
    swap
    · -- the cone vertex alone
      obtain ⟨i₀, hi₀⟩ := hu
      have hA₀ : i₀ ∈ A := by_contra fun h => hne ⟨i₀, Finset.mem_sdiff.2 ⟨hi₀, h⟩⟩
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (hA ▸ hA₀)
      refine ⟨δ' s c, fun i hi => ?_⟩
      have hiA : i ∈ A := by_contra fun h => hne ⟨i, Finset.mem_sdiff.2 ⟨hi, h⟩⟩
      obtain rfl := Finset.card_le_one.1 (hcard s hs) (a c)
        (Finset.mem_inter.2 ⟨hus hi₀, hA₀⟩) i (Finset.mem_inter.2 ⟨hus hi, hiA⟩)
      rw [hzc, hzc]
      simp [δ', if_neg hne]
      rfl
    have hsne : (s \ A).Nonempty := hne.mono (Finset.sdiff_subset_sdiff hus subset_rfl)
    obtain ⟨γ, hγ, hγd⟩ := hface (hoff hs hsne).1 (hoff hs hsne).2
      (Finset.sdiff_subset_sdiff hus subset_rfl) hne
    refine ⟨γ, fun i hi => ?_⟩
    by_cases hiA : i ∈ A
    swap
    · rw [hzv s i hiA, hzv u i hiA, lorentzRep_toHyperboloid,
        hγd i (Finset.mem_sdiff.2 ⟨hi, hiA⟩), Subgroup.coe_mul]
      rfl
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (hA ▸ hiA)
    have hu' := (K.isRelLowerSet_faces hs).2 hus hu
    have hsu := (hoff hu' hne)
    obtain ⟨w, hw⟩ := hne
    have hw' := single_mem_closedFace (ι := Fin n) hw
    have h1 := (hδ _ c (hoff hs hsne).1 (hoff hs hsne).2 (hins hs (hus hi))).1
      (closedFace_mono (Finset.sdiff_subset_sdiff hus subset_rfl) hw')
    obtain ⟨y, hy, hye⟩ := (hδ _ c hsu.1 hsu.2 (hins hu' hi)).1 hw'
    rw [hγ _ hw'] at h1
    have h2 := (eq_and_lorentzRep_cuspVector C h1
      (δ' := γ * δ (u \ A) c) ⟨y, hy, by rw [Subgroup.coe_mul, IsometryEquiv.mul_apply, hye]⟩).2
    rw [hzc, hzc, show δ' s c = δ (s \ A) c from if_pos hsne,
      show δ' u c = δ (u \ A) c from if_pos ⟨w, hw⟩, h2, Subgroup.coe_mul, map_mul]
    rfl
  · intro s hs hdis u hus hu γ hγ y hy
    obtain ⟨γ', hγ', hγd⟩ := hface hs hdis hus hu
    obtain ⟨i, hi⟩ := hu
    have h := hγ i hi
    rw [hzv s i (hnA hdis (hus hi)), hzv u i (hnA hdis (hus hi)), lorentzRep_toHyperboloid,
      sdiff_eq_left.2 hdis, sdiff_eq_left.2 (Disjoint.mono_left hus hdis), hγd i hi,
      Subgroup.coe_mul] at h
    rw [hγ' y hy, huniq _ (toHyperboloid_injective h)]
  · intro s hs hdis c hsc γ ε hγ hε
    have hcs : a c ∉ s := fun h => hnA hdis h (hA ▸ Finset.mem_image_of_mem a (Finset.mem_univ c))
    have hsd : insert (a c) s \ A = s := by
      rw [Finset.insert_sdiff_of_mem _ (hA ▸ Finset.mem_image_of_mem a (Finset.mem_univ c)),
        sdiff_eq_left.2 hdis]
    obtain ⟨i, hi⟩ := (K.isRelLowerSet_faces hs).1
    have h := hγ i hi
    rw [hzv _ i (hnA hdis hi), hzv _ i (hnA hdis hi), lorentzRep_toHyperboloid, hsd,
      sdiff_eq_left.2 hdis] at h
    have hγ1 : (1 : S.Γ) = γ := huniq ((d s i).1 q₀) (toHyperboloid_injective h)
    rw [hzc, show δ' (insert (a c) s) c = δ s c by
      simp [δ', hsd, (K.isRelLowerSet_faces hs).1]] at hε
    intro y hy
    rw [← hγ1, ← image_highPart_eq_of_cuspVector hε]
    exact (hδ s c hs hdis hsc).1 hy
  · intro v hv
    obtain ⟨b, hb, -, -, hfb⟩ := hsec {v} (K.singleton_mem v) (Finset.disjoint_singleton_left.2 hv)
    rwa [Finset.mem_singleton.1 hb] at hfb

end LowDimensionalTopology.Tower

end
