/-
The deep levels and the inner map of the sheet tower, and the pair of its two domains.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.DeepFunctions
import Canon.Lemmas.FloerApplications.HaydenSundberg.InnerMap
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.SheetTower

/-!
# Deep levels of a sheet tower

Two separate round circles, carried by a diffeomorphism deep into the placed slab of a sheet model,
give thin tubes, two balls and an inner map, so the data of a tower pair.  With strands of the
carried circles through the bores both domains of the pair have the homology that the topological
matching needs, once they are simply connected.

## Main results

* `FarFloer.HaydenSundberg.exists_deepLevels`.
* `FarFloer.HaydenSundberg.IsDeep.domains_homology`.
-/

open AlgebraicTopology CategoryTheory Set Metric Filter Function Knot
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.HaydenSundberg

open SimplyConnectedFour.Forms (H₂)

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The four-dimensional Euclidean space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The first integral homology functor. -/
private abbrev F₁ : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))

/-- A set of directions. -/
private abbrev dirs (F : E4 → ℝ) (c : ℝ) : Set E4 :=
  sphere (0 : E4) 1 ∩ {u | F u < c}

variable {S : SheetData} {ι₀ ι₀' ι₁ ι₁' : E3 → E3} (H : S.IsGood)
  (P : IsSheetPlacement S ι₀ ι₀') (Q : IsSheetPlacement S ι₁ ι₁')

include H P Q in
/-- **The deep levels of a sheet tower**: the tubes `b`, the balls `e` and the inner map `χ`, with
the data of a tower and the hypotheses on its inner slab. -/
theorem exists_deepLevels {C : Fin 2 → E3} {R : Fin 2 → ℝ} (hR : ∀ i, 0 < R i)
    (hsep : ∀ i j, i ≠ j → 2 * R i + 2 * R j ≤ dist (C i) (C j))
    {X X' : E3 → E3} (hX : ContDiff ℝ ∞ X) (hX' : ContDiff ℝ ∞ X') (hl : ∀ x, X' (X x) = x)
    (hr : ∀ y, X (X' y) = y) {KX : Set E3} (hKX : IsCompact KX) (hXfix : ∀ y ∉ KX, X' y = y)
    {n : ℕ} {L L' : FramedLink E3 n} (hiso : L.IsotopicB L')
    (hdeep : ∀ i p, torusQ (C i) (R i) p = 0 → X p ∈ ι₀ '' S.modelRegion ∧
      S.slabFun (ι₀' (X p)) < 3/2 ∧ ∃ j t, X p = L.toFun j t)
    (hL : ∀ j t, L.toFun j t ∈ ι₀ '' S.modelRegion)
    (hpos : ∀ j t, 0 < (fderiv ℝ (ι₁ ∘ ι₀') (L.toFun j t)).det)
    (himage : ∀ j t, ι₁ (ι₀' (L.toFun j t)) = L'.toFun j t)
    (hframe : ∀ j t, fderiv ℝ (ι₁ ∘ ι₀') (L.toFun j t) (L.framing j t) = L'.framing j t) :
    ∃ (b e : E3 → ℝ) (Y Y' : E3 → E3),
      (∃ r > 0, (∀ i, r ≤ R i / 2) ∧ b = roundTube C R r ∘ X' ∧
        e = nested (ballFun C R) (roundTube C R r) ∘ X') ∧
      IsDeep S ι₀ b ∧ (∀ i p, torusQ (C i) (R i) p = 0 → b (X p) = 1/2) ∧
      IsTowerTransport (1/20) (sphereFun 3 e)
        (transport (1/20) (dirSet (ι₀ '' S.modelRegion)) (sphereMap ι₀')
          (sphereFun (3/2) (S.middleFun ι₀ b)))
        (transport (1/20) (dirSet (ι₀ '' S.modelRegion)) (sphereMap ι₀')
          (sphereFun (1/2) S.slabG))
        (sphereFun (1/2) S.colFun) (dirSet univ) (dirSet univ) (dirSet (ι₀ '' S.modelRegion))
        (dirSet (ι₁ '' S.modelRegion)) (sphereMap Y) (sphereMap Y') (sphereMap ι₁ ∘ sphereMap ι₀')
        (sphereMap ι₀ ∘ sphereMap ι₁') ∧
      ∀ D K : Set E4, D = dirs (sphereFun 3 e) 2 →
        K = dirs (transport (1/20) (dirSet (ι₀ '' S.modelRegion)) (sphereMap ι₀')
          (sphereFun (3/2) (S.middleFun ι₀ b))) 1 →
        Subsingleton (F₁.obj (TopCat.of D)) ∧
          (∀ u ∈ K, ∀ v ∈ K, JoinedIn D u v → JoinedIn K u v) ∧
          ∀ u ∈ D, ∃ v ∈ K, JoinedIn D u v := by
  have hψ : ContDiffOn ℝ ∞ (ι₁ ∘ ι₀') (ι₀ '' S.modelRegion) := fun y hy =>
    ((Q.map _ (P.map' y hy).1).2.comp y (P.map' y hy).2.2).contDiffWithinAt
  obtain ⟨Y, Y', hY, hY', hYl, hYr, ⟨CY, hCY, hYfix⟩, NY, hNY, hLN, hYeq⟩ :=
    exists_innerMap hiso P.isOpen hψ hL hpos himage hframe
  -- an open set round the carried circles, deep in the placed slab
  have hc' : ContinuousOn (S.slabFun ∘ ι₀') (ι₀ '' S.modelRegion) := fun y hy =>
    (H.contDiff_slabFun.continuous.continuousAt.comp
      (P.map' y hy).2.2.continuousAt).continuousWithinAt
  obtain ⟨b, e, hform, hb, he, ⟨Kd, hKd, hout⟩, hval, hbreg, hereg, hbN, hlow, hcore, hball,
      hpieces⟩ :=
    exists_deepFunctions hR hsep hX hX' hl hr hKX hXfix
      ((hc'.isOpen_inter_preimage P.isOpen (isOpen_Iio (a := 3/2))).inter hNY)
      (fun i p hp => by
        obtain ⟨a, c, j, t, hjt⟩ := hdeep i p hp
        exact ⟨⟨a, c⟩, hjt ▸ hLN j t⟩)
  have D : IsDeep S ι₀ b :=
    { contDiff := hb
      pos := fun y => by linarith [(hval y).1.1]
      const := ⟨Kd, hKd, fun y hy => (hout y hy).1⟩
      regular := fun y hy => hbreg y (Or.inl hy)
      deep := fun y hy => ⟨ι₀' y, (hbN y hy).1.2, (P.map' y (hbN y hy).1.1).2.1⟩ }
  have hχ := isDirDiffeo_sphereMap isOpen_univ isOpen_univ hCY (subset_univ _) (subset_univ _)
    hYfix (fun x _ => ⟨mem_univ _, hYl x, hY.contDiffAt⟩)
    fun y _ => ⟨mem_univ _, hYr y, hY'.contDiffAt⟩
  have htransport := (D.isTowerModel H P Q).isTowerTransport (e := sphereFun 3 e)
    (χ := sphereMap Y) (χ' := sphereMap Y')
    (fun u hu => ⟨contDiffAt_sphereFun he hKd (fun y hy => (hout y hy).2) hu,
      sphereFun_mem (by norm_num) fun y => (hval y).2, fun h => by
        show fderiv ℝ (sphereFun 3 e ∘ fun y : E4 => ‖y‖⁻¹ • y) u ≠ 0
        rcases h with h | h
        · exact fderiv_sphereFun_comp_ne_zero he (by norm_num)
            (fun y hy => hereg y (Or.inl hy)) hu h
        · exact fderiv_sphereFun_comp_ne_zero he (by norm_num)
            (fun y hy => hereg y (Or.inr hy)) hu h⟩)
    (D.low H P (χ := Y) hlow fun y hy => hYeq (hbN y (by linarith)).2) hχ
    fun u hu _ => (mem_dirSet_iff hu).2
      ((eq_pole_or_stereoInv hu).imp_right fun ⟨x, hx⟩ => ⟨x, mem_univ x, hx⟩)
  refine ⟨b, e, Y, Y', hform, D, hcore, htransport, ?_⟩
  rintro _ _ rfl rfl
  refine deep_slab hX'.continuous hX.continuous hr (fun i => ball (C i) (2 * R i))
    (fun _ => isOpen_ball) (fun i j hij => ball_disjoint_ball (hsep i j hij)) hball
    (fun y hy => ?_) hpieces (D.dirs_transport_middle H P)
  rw [hlow y (Or.inr (by linarith))]
  linarith

variable {b : E3 → ℝ} {e : E4 → ℝ} {χ χ' : E4 → E4}

include H P Q in
/-- **Both domains of the sheet tower have the wanted homology** once they are simply connected,
if strands of a set on which the pulled back tubes are low pass each bore once. -/
theorem IsDeep.domains_homology (D : IsDeep S ι₀ b)
    (T : IsTowerTransport (1/20) e
      (transport (1/20) (dirSet (ι₀ '' S.modelRegion)) (sphereMap ι₀')
        (sphereFun (3/2) (S.middleFun ι₀ b)))
      (transport (1/20) (dirSet (ι₀ '' S.modelRegion)) (sphereMap ι₀') (sphereFun (1/2) S.slabG))
      (sphereFun (1/2) S.colFun) (dirSet univ) (dirSet univ) (dirSet (ι₀ '' S.modelRegion))
      (dirSet (ι₁ '' S.modelRegion)) χ χ' (sphereMap ι₁ ∘ sphereMap ι₀')
      (sphereMap ι₀ ∘ sphereMap ι₁'))
    (hslab : ∀ A B : Set E4, A = dirs e 2 →
      B = dirs (transport (1/20) (dirSet (ι₀ '' S.modelRegion)) (sphereMap ι₀')
        (sphereFun (3/2) (S.middleFun ι₀ b))) 1 →
      Subsingleton (F₁.obj (TopCat.of A)) ∧
        (∀ u ∈ B, ∀ v ∈ B, JoinedIn A u v → JoinedIn B u v) ∧
        ∀ u ∈ A, ∃ v ∈ B, JoinedIn A u v)
    {Z : Set E3} (hZ : ∀ x ∈ Z, x ∈ S.modelRegion ∧ b (ι₀ x) < 1)
    {σ Λ : Type} [Fintype σ] [Fintype Λ] [DecidableEq Λ] (strand : σ → Fin 2)
    (p q : σ → E3) (hp : ∀ s, 0 < S.across (p s)) (hq : ∀ s, S.across (q s) < 0)
    (hstrand : ∀ s, JoinedIn (Z ∩ S.bore (![2, 3] (strand s))) (p s) (q s))
    (rep : Λ → E3) (src tgt : σ → Λ)
    (hsrc : ∀ s, JoinedIn (Z ∩ S.core) (p s) (rep (src s)))
    (htgt : ∀ s, JoinedIn (Z ∩ S.core) (q s) (rep (tgt s)))
    (w : Fin 2 → σ → ℤ)
    (hcount : ∀ i j, ∑ s, (if strand s = i then w j s else 0) = if i = j then 1 else 0)
    (hclose : ∀ j l, ∑ s, (if src s = l then w j s else 0) = ∑ s, if tgt s = l then w j s else 0) :
    (∀ [SimplyConnectedSpace {y | 0 ≤ towerFun e
          (transport (1/20) (dirSet (ι₀ '' S.modelRegion)) (sphereMap ι₀')
            (sphereFun (3/2) (S.middleFun ι₀ b)))
          (transport (1/20) (dirSet (ι₀ '' S.modelRegion)) (sphereMap ι₀')
            (sphereFun (1/2) S.slabG))
          (sphereFun (1/2) S.colFun) y}],
      ConnectedSpace {y | towerFun e
          (transport (1/20) (dirSet (ι₀ '' S.modelRegion)) (sphereMap ι₀')
            (sphereFun (3/2) (S.middleFun ι₀ b)))
          (transport (1/20) (dirSet (ι₀ '' S.modelRegion)) (sphereMap ι₀')
            (sphereFun (1/2) S.slabG))
          (sphereFun (1/2) S.colFun) y = 0} ∧
      Subsingleton (F₁.obj (TopCat.of {y | towerFun e
          (transport (1/20) (dirSet (ι₀ '' S.modelRegion)) (sphereMap ι₀')
            (sphereFun (3/2) (S.middleFun ι₀ b)))
          (transport (1/20) (dirSet (ι₀ '' S.modelRegion)) (sphereMap ι₀')
            (sphereFun (1/2) S.slabG))
          (sphereFun (1/2) S.colFun) y = 0})) ∧
      Subsingleton (H₂ {y | 0 ≤ towerFun e
          (transport (1/20) (dirSet (ι₀ '' S.modelRegion)) (sphereMap ι₀')
            (sphereFun (3/2) (S.middleFun ι₀ b)))
          (transport (1/20) (dirSet (ι₀ '' S.modelRegion)) (sphereMap ι₀')
            (sphereFun (1/2) S.slabG))
          (sphereFun (1/2) S.colFun) y})) ∧
    ∀ e' k' g' : E4 → ℝ, e' = transport (1/20) (dirSet univ) χ' e →
      k' = transport (1/20) (dirSet (ι₁ '' S.modelRegion)) (sphereMap ι₀ ∘ sphereMap ι₁')
        (transport (1/20) (dirSet (ι₀ '' S.modelRegion)) (sphereMap ι₀')
          (sphereFun (3/2) (S.middleFun ι₀ b))) →
      g' = transport (1/20) (dirSet (ι₁ '' S.modelRegion)) (sphereMap ι₀ ∘ sphereMap ι₁')
        (transport (1/20) (dirSet (ι₀ '' S.modelRegion)) (sphereMap ι₀')
          (sphereFun (1/2) S.slabG)) →
      ∀ [SimplyConnectedSpace {y | 0 ≤ towerFun e' k' g' (sphereFun (1/2) S.colFun) y}],
      ConnectedSpace {y | towerFun e' k' g' (sphereFun (1/2) S.colFun) y = 0} ∧
      Subsingleton (F₁.obj
        (TopCat.of {y | towerFun e' k' g' (sphereFun (1/2) S.colFun) y = 0})) ∧
      Subsingleton (H₂ {y | 0 ≤ towerFun e' k' g' (sphereFun (1/2) S.colFun) y}) := by
  have hsub : Z ⊆ {x | S.middleFun ι₀ b x < 1} := fun x hx =>
    (D.middleFun_lt_one_iff H P).2 (hZ x hx)
  obtain ⟨hhc, hgc, hgen⟩ := D.slices H P Q strand p q hp hq
    (fun s => (hstrand s).mono (inter_subset_inter_left _ hsub)) rep src tgt
    (fun s => (hsrc s).mono (inter_subset_inter_left _ hsub))
    (fun s => (htgt s).mono (inter_subset_inter_left _ hsub)) w hcount hclose
  obtain ⟨hgc', hgen'⟩ := (D.isTowerModel H P Q).slices hgen
  obtain ⟨he₁, hπ, hmeet⟩ := hslab _ _ rfl rfl
  refine ⟨fun {_} => T.isTowerPair.domain_homology_of_slices he₁ hπ hmeet (hgen' _ _),
    fun e' k' g' he' hk' hg' => ?_⟩
  subst he' hk' hg'
  intro _
  exact T.isTowerPair.domain_homology_of_slices' he₁ hπ hmeet (hgen' _ _)

end FarFloer.HaydenSundberg

end
