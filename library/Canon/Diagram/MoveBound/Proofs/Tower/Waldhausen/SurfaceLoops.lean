/-
Walks of a listed surface that are null in the space around it.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.WalkEquivalence
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Loops

/-!
# Null loops of a listed surface

A listed complex lies on a surface in the space of a second list, with a retraction of the surface
close to the identity, and discs retreat into the surface.  If the labels of the second list next
to a closed walk of the first make a null walk, the walk is null by moves.

## Main results

* `LowDimensionalTopology.Tower.exists_movesWithin_of_discsRetreat`.
-/

open Set Function
open LowDimensionalTopology.ListedGroup Manifold3
open NormalSurfaces.Conjugacy (walkVal labelPoint faceSet faceSet_subset convex_faceSet
  mem_faceSet mem_tetrahedraSpace)
open Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

variable {c dY : ℕ × List (List ℕ)}

/-- A walk of the values along a map of the labels. -/
theorem walkVal_map_label {G : Type*} [Group G] (σ : ℕ → ℕ → G)
    (f : Fin (c.1 + 1) → Fin (dY.1 + 1)) (g : ℕ → ℕ) (hg : ∀ x : Fin (c.1 + 1), g x = f x) :
    ∀ w : List (Fin (c.1 + 1)),
      walkVal (fun x y => σ (g x) (g y)) (w.map Fin.val) = walkVal σ ((w.map f).map Fin.val)
  | [] => rfl
  | [_] => rfl
  | x :: z :: w => by
    simp only [List.map_cons, walkVal, hg]
    exact congrArg _ (by simpa [List.map_cons] using walkVal_map_label σ f g hg (z :: w))

/-- Paths with the same points have the same value. -/
theorem toFun_cast {X G : Type*} [TopologicalSpace X] [Group G] (τ : PathTransport X G)
    {x y x' y' : X} (γ : Path x y) (δ : Path x' y') (h : ∀ t, γ t = δ t) :
    τ.toFun γ = τ.toFun δ := by
  obtain rfl : x = x' := by rw [← γ.source, h, δ.source]
  obtain rfl : y = y' := by rw [← γ.target, h, δ.target]
  rw [Path.ext (funext h)]

/-- **Null in the space around is null in the surface.** -/
theorem exists_movesWithin_of_discsRetreat {S : Set (Fin (dY.1 + 1) → ℝ)}
    (hr : DiscsRetreat (tetrahedraSpace dY) S) {f : Fin (c.1 + 1) → Fin (dY.1 + 1)}
    {Ψ : (Fin (c.1 + 1) → ℝ) → Fin (dY.1 + 1) → ℝ}
    {G : (Fin (dY.1 + 1) → ℝ) → Fin (c.1 + 1) → ℝ} (hΨ : Continuous Ψ)
    (hplace : ∀ m ∈ c.2, ∀ u ∈ faceSet c.1 m, Ψ u ∈ S ∧ G (Ψ u) ∈ faceSet c.1 m ∧
      ∃ l ∈ dY.2, Ψ u ∈ faceSet dY.1 l ∧ ∀ i, u i ≠ 0 → (f i : ℕ) ∈ l)
    (hS : S ⊆ tetrahedraSpace dY) (hG : Continuous G) (hGS : MapsTo G S (tetrahedraSpace c))
    (hstep : ∀ x y, listFace c x x y → listFace dY (f x) (f x) (f y))
    {w : List (Fin (c.1 + 1))} {a : Fin (c.1 + 1)} (h₀ : w.head? = some a)
    (h₁ : w.getLast? = some a) (hw : w.IsChain fun x y => listFace c x x y)
    (ha : listFace c a a a) (hnull : ∃ n, MovesWithin (listFace dY) n (w.map f) [f a]) :
    ∃ n, MovesWithin (listFace c) n w [a] := by
  suffices hval : walkVal (stepVal c) (w.map Fin.val) = 1 by
    obtain ⟨t, rfl⟩ := exists_eq_cons h₀
    obtain ⟨b, hb, hn⟩ := isNullPath_of_walkVal_eq_one hw h₁ hval
    exact (Option.some.inj (h₀.symm.trans hb)) ▸ hn
  have hwalk : isWalk c (a : ℕ) a (w.map Fin.val) := by
    obtain ⟨t, rfl⟩ := exists_eq_cons h₀
    exact isWalk_of_isChain (sameMember_iff_listFace.2 ha) hw h₁
  -- the push onto the labels beside the walk
  let R : (Fin (c.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ :=
    ∑ i, (LinearMap.proj i).smulRight (Pi.single (f i) 1)
  have hR : ∀ u v, R u v = ∑ i, if v = f i then u i else 0 := fun u v => by
    simp [R, Pi.single_apply]
  have hRl : ∀ {m : List ℕ} {u : Fin (c.1 + 1) → ℝ}, u ∈ faceSet c.1 m → ∀ {l : List ℕ},
      (∀ i, u i ≠ 0 → (f i : ℕ) ∈ l) → R u ∈ faceSet dY.1 l := fun {m u} hu {l} hl => by
    obtain ⟨⟨h0, h1⟩, -⟩ := mem_faceSet.1 hu
    refine mem_faceSet.2 ⟨⟨fun v => hR u v ▸ Finset.sum_nonneg fun i _ => ?_, ?_⟩, fun v hv => ?_⟩
    · split_ifs
      exacts [h0 i, le_rfl]
    · simp_rw [hR]
      rw [Finset.sum_comm]
      simpa using h1
    · refine hR u v ▸ Finset.sum_eq_zero fun i _ => ?_
      split_ifs with e
      · exact by_contra fun hne => hv (e ▸ hl i hne)
      · rfl
  have hmemc : ∀ u ∈ tetrahedraSpace c, ∃ m ∈ c.2, u ∈ faceSet c.1 m := fun u hu =>
    (mem_tetrahedraSpace.1 hu).imp fun m h => ⟨h.1, mem_faceSet.2 h.2⟩
  have hface : ∀ {n : ℕ} {L : List (List ℕ)} {m : List ℕ}, m ∈ L →
      ∀ {u : Fin (n + 1) → ℝ}, u ∈ faceSet n m → u ∈ tetrahedraSpace (n, L) :=
    fun {n L m} hm {u} hu => faceSet_subset (c := (n, L)) hm (List.Subset.refl m) hu
  have hΨS : ∀ u ∈ tetrahedraSpace c, Ψ u ∈ S := fun u hu =>
    let ⟨m, hm, hum⟩ := hmemc u hu
    (hplace m hm u hum).1
  have hRY : ∀ u ∈ tetrahedraSpace c, R u ∈ tetrahedraSpace dY := fun u hu => by
    obtain ⟨m, hm, hum⟩ := hmemc u hu
    obtain ⟨-, -, l, hl, -, hl'⟩ := hplace m hm u hum
    exact hface hl (hRl hum hl')
  let pS : C(tetrahedraSpace c, S) := ⟨fun u => ⟨Ψ u, hΨS u u.2⟩, by fun_prop⟩
  let pY : C(tetrahedraSpace c, tetrahedraSpace dY) :=
    ⟨fun u => ⟨Ψ u, hS (hΨS u u.2)⟩, by fun_prop⟩
  let rY : C(tetrahedraSpace c, tetrahedraSpace dY) :=
    ⟨fun u => ⟨R u, hRY u u.2⟩, ((LinearMap.continuous_of_finiteDimensional R).comp
      continuous_subtype_val).subtype_mk _⟩
  let back : C(S, tetrahedraSpace c) := ⟨fun z => ⟨G z, hGS z.2⟩, by fun_prop⟩
  have hpr : pY.Homotopic rY := ⟨{
    toFun := fun q => ⟨(1 - (q.1 : ℝ)) • Ψ (q.2 : Fin (c.1 + 1) → ℝ) + (q.1 : ℝ) • R q.2, by
      obtain ⟨m, hm, hum⟩ := hmemc _ q.2.2
      obtain ⟨-, -, l, hl, hΨl, hl'⟩ := hplace m hm _ hum
      exact hface hl (convex_faceSet dY.1 l hΨl (hRl hum hl') (sub_nonneg.2 q.1.2.2) q.1.2.1
        (sub_add_cancel _ _))⟩
    continuous_toFun := by
      have := LinearMap.continuous_of_finiteDimensional R
      fun_prop
    map_zero_left := fun u => Subtype.ext (by simp [pY])
    map_one_left := fun u => Subtype.ext (by simp [rY]) }⟩
  have hback : (back.comp pS).Homotopic (ContinuousMap.id _) := ⟨{
    toFun := fun q => ⟨(1 - (q.1 : ℝ)) • G (Ψ (q.2 : Fin (c.1 + 1) → ℝ)) +
        (q.1 : ℝ) • (q.2 : Fin (c.1 + 1) → ℝ), by
      obtain ⟨m, hm, hum⟩ := hmemc _ q.2.2
      exact hface hm (convex_faceSet c.1 m (hplace m hm _ hum).2.1 hum (sub_nonneg.2 q.1.2.2)
        q.1.2.1 (sub_add_cancel _ _))⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun u => Subtype.ext (by simp [back, pS])
    map_one_left := fun u => Subtype.ext (by simp) }⟩
  -- the loop of the walk
  obtain ⟨γ, hγ⟩ := exists_walkPath hwalk
  let g : ℕ → ℕ := fun x => if hx : x < c.1 + 1 then (f ⟨x, hx⟩ : ℕ) else 0
  have hg : ∀ x : Fin (c.1 + 1), g x = f x := fun x => dif_pos x.isLt
  have hval : ((labelTransport dY).comap rY).toFun γ = 1 := by
    rw [hγ ((labelTransport dY).comap rY) (fun x y => stepVal dY (g x) (g y)) fun x y h => ?_]
    · rw [walkVal_map_label (stepVal dY) f g hg, ← walkVal_edgeVal ((List.isChain_map f).2
        (hw.imp fun x y => hstep x y))]
      obtain ⟨n, hn⟩ := hnull
      rw [edgeWalkVal_eq_of_movesWithin hn]
      rfl
    · obtain ⟨hx, hy, m, hm, hxm, hym⟩ := h
      set x' : Fin (c.1 + 1) := ⟨x, Nat.lt_succ_of_le hx⟩
      set y' : Fin (c.1 + 1) := ⟨y, Nat.lt_succ_of_le hy⟩
      have hxy : SameMember dY (g x') (g y') := by
        rw [hg, hg]
        exact sameMember_iff_listFace.2 (hstep x' y' ⟨m, hm, hxm, hxm, hym⟩)
      refine Eq.trans (toFun_cast (labelTransport dY) _ (stepPath hxy) fun t => Subtype.ext ?_)
        (labelTransport_stepPath hxy)
      have hpt : ∀ z : Fin (c.1 + 1), R (labelPoint c.1 z) = labelPoint dY.1 (g z) := fun z => by
        funext v
        rw [hR, Finset.sum_eq_single z (fun i _ hi => by simp [labelPoint, Fin.val_inj, hi])
          (by simp), hg]
        simp [labelPoint, Fin.ext_iff]
      show R ((1 - (t : ℝ)) • labelPoint c.1 x' + (t : ℝ) • labelPoint c.1 y') = _
      rw [map_add, map_smul, map_smul, hpt, hpt]
      rfl
  -- null beside, so null on the surface, so null
  have hRnull : (γ.map rY.continuous).Homotopic (Path.refl _) :=
    homotopic_iff_labelTransport.2 (hval.trans ((labelTransport dY).map_refl _).symm)
  have hcirc : rY.comp γ.circleCurve = (γ.map rY.continuous).circleCurve :=
    ContinuousMap.ext fun z => by
      obtain ⟨t, rfl⟩ := Canon.surjective_exp_two_pi z
      simp [Path.circleCurve_exp]
  have hnullY : (pY.comp γ.circleCurve).Nullhomotopic := by
    refine ⟨rY (labelVertex (sameMember_left hwalk)), (hpr.comp (.refl _)).trans ?_⟩
    rw [hcirc]
    convert Canon.homotopic_circleCurve hRnull using 1
    refine ContinuousMap.ext fun z => ?_
    obtain ⟨t, rfl⟩ := Canon.surjective_exp_two_pi z
    simp [Path.circleCurve_exp]
  obtain ⟨p, hp⟩ := (hr.nullhomotopic (pS.comp γ.circleCurve) (pY.comp γ.circleCurve)
    (fun z => rfl) hnullY).comp_right back
  have hnullc : γ.circleCurve.Nullhomotopic :=
    ⟨p, ((hback.symm.comp (.refl γ.circleCurve))).trans hp⟩
  have hzero := (labelTransport c).map_homotopic
    (Canon.homotopic_refl_of_nullhomotopic_circleCurve hnullc)
  rw [(labelTransport c).map_refl,
    hγ (labelTransport c) (stepVal c) fun _ _ h => labelTransport_stepPath h] at hzero
  exact hzero

end LowDimensionalTopology.Tower
