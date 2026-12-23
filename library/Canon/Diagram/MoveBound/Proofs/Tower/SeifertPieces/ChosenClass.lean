/-
A bounded class for a pair of tori, with a fibre chosen for it.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandClass
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.ChartFibre

/-!
# The chosen fibre and its bounded class

On two matched levels there are matched fibres and a bounded class of the first level that winds
trivially along the fibre and has no lift on two given tori.  If the group is not commutative this
is the class of the pair for the given fibre.  If it is, every class that is not exact has no lift
on either torus, a bounded one exists, and the primitive class of a torus that it kills is taken
as the fibre.

## Main results

* `LowDimensionalTopology.Tower.exists_torus_map`: a linear map of the torus with a given first column.
* `LowDimensionalTopology.Tower.exists_primitive_killed`: a winding kills a primitive class of the torus.
* `LowDimensionalTopology.Tower.IsSeifertMatched.exists_chosen_pairClass`: the fibres and the class.

This file contains auxiliary lemmas only.
-/

open Set Topology Real
open scoped unitInterval
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (walkVal mem_tetrahedraSpace)
open LowDimensionalTopology.ListedGroup
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath mapOfEq)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The winding of a composite at a named point. -/
theorem circleHom_comp_of_eq {N N' : Type*} [TopologicalSpace N] [TopologicalSpace N']
    (F : C(N', Circle)) (f : C(N, N')) {x : N} {y : N'} (h : f x = y) (v : FundamentalGroup N x) :
    circleHom (F.comp f) x v = circleHom F y (mapOfEq f h v) := by
  subst h
  rw [NormalSurfaces.SeifertClass.mapOfEq_rfl, circleHom_comp]

/-- **A linear map of the torus** with the first column `(a, b)`. -/
theorem exists_torus_map {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    ∃ (A : C(Circle × Circle, Circle × Circle)) (h : A (1, 1) = (1, 1)), Function.Bijective A ∧
      mapOfEq A h firstCircle = (FundamentalGroup.torusEquiv (1 : Circle) 1).symm
        (Multiplicative.ofAdd a, Multiplicative.ofAdd b) := by
  let M : ℤ → ℤ → C(Circle × Circle, Circle) := fun m n =>
    (Circle.zpowMap m).comp ContinuousMap.fst * (Circle.zpowMap n).comp ContinuousMap.snd
  let L : ℤ → ℤ → ℤ → ℤ → C(Circle × Circle, Circle × Circle) := fun p q p' q' =>
    (M p p').prodMk (M q q')
  have hL : ∀ p q p' q' (u : Circle × Circle),
      L p q p' q' u = (u.1 ^ p * u.2 ^ p', u.1 ^ q * u.2 ^ q') := fun p q p' q' u => rfl
  have h11 : L a b c d (1, 1) = (1, 1) := by simp [hL]
  have hinv : ∀ p q p' q' r s r' s' : ℤ, p * r + p' * s = 1 → p * r' + p' * s' = 0 →
      q * r + q' * s = 0 → q * r' + q' * s' = 1 →
      ∀ u, L p q p' q' (L r s r' s' u) = u := fun p q p' q' r s r' s' h1 h2 h3 h4 u => by
    rw [hL, hL]
    refine Prod.ext ?_ ?_ <;>
      simp only [mul_zpow, ← zpow_mul]
    · rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add,
        show r * p + s * p' = 1 by linarith, show r' * p + s' * p' = 0 by linarith,
        zpow_one, zpow_zero, mul_one]
    · rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add,
        show r * q + s * q' = 0 by linarith, show r' * q + s' * q' = 1 by linarith,
        zpow_one, zpow_zero, one_mul]
  have hbij : Function.Bijective (L a b c d) :=
    Function.bijective_iff_has_inverse.2 ⟨L d (-b) (-c) a,
      hinv d (-b) (-c) a a b c d (by linarith) (by ring) (by ring) (by linarith),
      hinv a b c d d (-b) (-c) a (by linarith) (by ring) (by ring) (by linarith)⟩
  refine ⟨L a b c d, h11, hbij, (FundamentalGroup.torusEquiv (1 : Circle) 1).eq_symm_apply.2 ?_⟩
  refine Prod.ext ?_ ?_
  · rw [FundamentalGroup.torusEquiv_fst]
    refine (circleHom_comp_of_eq ContinuousMap.fst (L a b c d) h11 firstCircle).symm.trans ?_
    refine (circleHom_monomial a c firstCircle).trans ?_
    simp [firstCircle, ← ofAdd_zsmul]
  · rw [FundamentalGroup.torusEquiv_snd]
    refine (circleHom_comp_of_eq ContinuousMap.snd (L a b c d) h11 firstCircle).symm.trans ?_
    refine (circleHom_monomial b d firstCircle).trans ?_
    simp [firstCircle, ← ofAdd_zsmul]

/-- A winding on the torus is trivial on a primitive class. -/
theorem exists_primitive_killed
    (χ : FundamentalGroup (Circle × Circle) (1, 1) →* Multiplicative ℤ) :
    ∃ a b c d : ℤ, a * d - b * c = 1 ∧ χ ((FundamentalGroup.torusEquiv (1 : Circle) 1).symm
      (Multiplicative.ofAdd a, Multiplicative.ofAdd b)) = 1 := by
  set T := FundamentalGroup.torusEquiv (1 : Circle) 1
  set m := (χ (T.symm (.ofAdd 1, 1))).toAdd with hm
  set n := (χ (T.symm (1, .ofAdd 1))).toAdd with hn
  have hval : ∀ a b : ℤ, χ (T.symm (.ofAdd a, .ofAdd b)) = .ofAdd (a * m + b * n) := fun a b => by
    rw [show ((Multiplicative.ofAdd a, Multiplicative.ofAdd b) :
        Multiplicative ℤ × Multiplicative ℤ) =
      (Multiplicative.ofAdd 1, 1) ^ a * (1, Multiplicative.ofAdd 1) ^ b by
        simp [← ofAdd_zsmul], map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow]
    refine Multiplicative.toAdd.injective ?_
    simp [m, n]
    ring
  by_cases h0 : m = 0 ∧ n = 0
  · exact ⟨1, 0, 0, 1, by norm_num, by rw [hval, h0.1, h0.2]; simp⟩
  obtain ⟨k, m', n', -, hco, hm', hn'⟩ := Int.exists_gcd_one' (m := m) (n := n)
    (Nat.pos_of_ne_zero fun h => h0 (Int.gcd_eq_zero_iff.1 h))
  obtain ⟨p, q, hpq⟩ := Int.isCoprime_iff_gcd_eq_one.2 hco
  exact ⟨n', -m', p, q, by linarith, by rw [hval, hm', hn']; ring_nf; rfl⟩

namespace IsSeifertMatched

variable {t t' : ℕ} {X X' : Set (EuclideanSpace ℝ (Fin 3))}
  {h : ∀ x : X, FundamentalGroup X x} {h' : ∀ x : X', FundamentalGroup X' x}
  {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {c : ℕ × List (List ℕ)}

/-- **Matched fibres and a bounded class for a pair of tori.** -/
theorem exists_chosen_pairClass (hX : IsSeifertLevel t X h) (hX' : IsSeifertLevel t' X' h')
    (hm : IsSeifertMatched X h X' h' g) (hne : ¬ IsConnected (frontier X))
    (e : tetrahedraSpace c ≃ₜ X) {L : List (List ℕ)} (hL : ∀ m ∈ L, m ∈ c.2)
    (hLF : ∀ u, (e u : EuclideanSpace ℝ (Fin 3)) ∈ frontier X ↔ u.1 ∈ tetrahedraSpace (c.1, L))
    {xa xb : EuclideanSpace ℝ (Fin 3)} (hxa : xa ∈ frontier X) (hxb : xb ∈ frontier X)
    (hab : connectedComponentIn (frontier X) xa ≠ connectedComponentIn (frontier X) xb) :
    ∃ (h₂ : ∀ x : X, FundamentalGroup X x) (h₂' : ∀ x : X', FundamentalGroup X' x),
      IsSeifertLevel t X h₂ ∧ IsSeifertLevel t' X' h₂' ∧ IsSeifertMatched X h₂ X' h₂' g ∧
      ∃ (z : ℕ → ℕ → ℤ) (G : C(tetrahedraSpace c, Circle)),
        IsListCocycle c z ∧ IsCocycleMap c z G ∧ (∀ u v, (z u v).natAbs ≤ pairClassBound c.1) ∧
        (∀ u, (e u : EuclideanSpace ℝ (Fin 3)) ∈
            frontier X \ (connectedComponentIn (frontier X) xa ∪
              connectedComponentIn (frontier X) xb) → G u = 1) ∧
        (∀ x : X, circleHom (G.comp (e.symm : C(X, tetrahedraSpace c))) x (h₂ x) = 1) ∧
        ∀ y, y = xa ∨ y = xb → ¬ ∃ θ : X → ℝ,
          ContinuousOn θ {x : X | x.1 ∈ connectedComponentIn (frontier X) y} ∧
          ∀ x : X, x.1 ∈ connectedComponentIn (frontier X) y →
            Circle.exp (θ x) = G (e.symm x) := by
  classical
  by_cases hcomm : ∃ (x : X) (a b : FundamentalGroup X x), ¬ Commute a b
  · exact ⟨h, h', hX, hX', hm, exists_bounded_pairClass hX hne hcomm e hL hLF hxa hxb hab⟩
  simp only [not_exists, not_not] at hcomm
  have hsubX := hX.polyhedron.isCompact.isClosed.frontier_subset
  obtain ⟨hT, ⟨S, S', hS, hS', hSS⟩, hsurj⟩ :=
    hX.annulus_of_commute hne (hcomm ⟨xa, hsubX hxa⟩)
  obtain ⟨φ, hφ, -⟩ := hX.exists_frontierChart (x := ⟨xa, hsubX hxa⟩) hxa
  have : ConnectedSpace X := isConnected_iff_connectedSpace.1 hX.isConnected
  have := hX.isManifold.pathConnectedSpace
  have : PathConnectedSpace (tetrahedraSpace c) :=
    e.symm.surjective.pathConnectedSpace e.symm.continuous
  obtain ⟨a₀, ha₀⟩ : ∃ a, SameMember c a a := by
    obtain ⟨m, hm, hs, h0⟩ := mem_tetrahedraSpace.1 (e.symm ⟨xa, hsubX hxa⟩).2
    obtain ⟨o, ho⟩ : ∃ o : Fin (c.1 + 1), (o : ℕ) ∈ m := by
      by_contra! hno
      simpa [fun i => h0 i (hno i)] using hs.2
    exact ⟨o, Nat.lt_succ_iff.1 o.isLt, Nat.lt_succ_iff.1 o.isLt, m, hm, ho, ho⟩
  have hid : ∀ m ∈ c.2, ∃ M ∈ c.2, m ⊆ M := fun m hm => ⟨m, hm, List.Subset.refl m⟩
  -- a class that is not exact
  obtain ⟨z', hz', hne'⟩ : ∃ z', IsListCocycle c z' ∧
      (fun u v => (z' u v : ℚ)) ∉ potentialCochains c c.2 := by
    let M := MulEquiv.ofBijective (FundamentalGroup.map φ (1, 1))
      ⟨hX.injective_map_torus hT hφ.isEmbedding hφ.range_eq, hsurj φ hφ⟩
    let P := fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath (φ (1, 1)) (e (labelVertex ha₀)))
    let ψ : FundamentalGroup X (e (labelVertex ha₀)) →* Multiplicative ℤ :=
      ((MonoidHom.fst _ _).comp (FundamentalGroup.torusEquiv 1 1).toMonoidHom).comp
        (M.symm.toMonoidHom.comp P.symm.toMonoidHom)
    obtain ⟨z', hz', hzψ⟩ := exists_cocycle_of_hom ha₀
      (ψ.comp (FundamentalGroup.map (e : C(tetrahedraSpace c, X)) (labelVertex ha₀)))
    refine ⟨z', hz', fun hU => ?_⟩
    obtain ⟨G', hG'⟩ := exists_affine_circleMap hz'
    obtain ⟨q, hq⟩ := (FundamentalGroup.map_homeomorph_bijective e (labelVertex ha₀)).2
      (P (M firstCircle))
    have h1 := hzψ G' hG' q
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    obtain ⟨l, hl, -, hlG⟩ := exists_walk_winding (c := c) (L := c.2) hid ha₀ γ
    have h2 := hlG z' G' hz' hG'
    rw [cocycleWalkSum_eq_zero_of_mem hU hl, ofAdd_zero] at h2
    have h3 := h1.symm.trans ((circleHom_eq_of_values G' _ γ γ fun s => rfl).trans h2)
    simp only [MonoidHom.comp_apply, hq] at h3
    simp [ψ, firstCircle] at h3
  obtain ⟨z, hz, -, hzU, hzb⟩ := exists_bounded_cocycle_vanishing (c := c) []
    (potentialCochains c c.2) (fun y y' ⟨f, hf⟩ hy => ⟨f, fun u v huv => by
      rw [← hy u v huv.1 huv.2.1]; exact hf u v huv⟩)
    ⟨z', hz', fun u v ⟨_, _, m, hm, _⟩ => absurd hm (List.not_mem_nil), hne'⟩
  obtain ⟨G, hG⟩ := exists_affine_circleMap hz
  set GX : C(X, Circle) := G.comp (e.symm : C(X, tetrahedraSpace c)) with hGX
  -- it winds somewhere
  have hnt : ∀ x, circleHom GX x ≠ 1 := fun x h1 => hzU <| by
    obtain ⟨f, hf⟩ := exists_potential (c := c) (L := c.2) hid hz fun a l hl => by
      have ha := sameMember_left hl
      obtain ⟨γ, hγ⟩ := exists_path_of_walk hl ha ha
      obtain ⟨l', -, hlv', hlG⟩ := exists_walk_winding (c := c) (L := c.2) hid ha γ
      have hv := congrArg (cocycleHom hz) (hγ.symm.trans hlv')
      rw [cocycleHom_walkVal, cocycleHom_walkVal, Multiplicative.ofAdd.injective.eq_iff] at hv
      rw [hv]
      refine Multiplicative.ofAdd.injective ((hlG z G hz hG).symm.trans ?_)
      refine (circleHom_eq_of_values _ GX γ (γ.map e.continuous) fun s => ?_).trans ?_
      · exact congrArg G (e.symm_apply_apply _).symm
      obtain ⟨v, hv⟩ := (fundamentalGroupMulEquivOfPath
        (PathConnectedSpace.somePath x (e (labelVertex ha)))).surjective
          (fromPath (qmk (γ.map e.continuous)))
      rw [← hv, circleHom_mulEquivOfPath, h1]
      rfl
    exact ⟨fun v => (f v : ℚ), fun u v huv => by
      show ((z u v : ℤ) : ℚ) = _
      rw [hf u v huv]
      push_cast
      rfl⟩
  -- the chart whose first circle it kills
  obtain ⟨p, q, r, s, hdet, hkill⟩ := exists_primitive_killed (circleHom (GX.comp φ) (1, 1))
  obtain ⟨A, hA1, hA, hAv⟩ := exists_torus_map hdet
  have hφA : IsFrontierChart (φ.comp A) := by
    refine ⟨hφ.isEmbedding.comp (A.continuous.isClosedEmbedding hA.1).isEmbedding, ?_⟩
    rw [ContinuousMap.coe_comp, range_comp φ A, hA.2.range_eq, image_univ, hφ.range_eq,
      Function.comp_apply, hA1]
  obtain ⟨h₂, h₂', hX₂, hX₂', hm₂, h0⟩ :=
    hm.exists_chart_fibre hX hX' hne (hcomm ⟨xa, hsubX hxa⟩) hφA
  refine ⟨h₂, h₂', hX₂, hX₂', hm₂, z, G, hz, hG,
    fun u v => (hzb u v).trans (Nat.le_add_right _ _), fun u hu => ?_, fun x => ?_,
    fun y hy ⟨θ, hθ, hθe⟩ => ?_⟩
  · -- two tori only
    refine absurd ?_ hu.2
    have hsep : ∀ R : Set _, IsPreconnected R → R ⊆ frontier X → ∀ v w, v ∈ R → w ∈ R →
        v ∈ connectedComponentIn (frontier X) w := fun R hR hRX v w hv hw =>
      hR.subset_connectedComponentIn hw hRX hv
    have hSX : S ⊆ frontier X := hSS ▸ subset_union_left
    have hSX' : S' ⊆ frontier X := hSS ▸ subset_union_right
    rcases hSS.subset hu.1 with hu' | hu' <;> rcases hSS.subset hxa with ha | ha <;>
      rcases hSS.subset hxb with hb | hb
    all_goals first
      | exact Or.inl (hsep S hS hSX _ _ hu' ha) | exact Or.inl (hsep S' hS' hSX' _ _ hu' ha)
      | exact Or.inr (hsep S hS hSX _ _ hu' hb) | exact Or.inr (hsep S' hS' hSX' _ _ hu' hb)
      | exact absurd (connectedComponentIn_eq (hsep S hS hSX _ _ hb ha)) hab
      | exact absurd (connectedComponentIn_eq (hsep S' hS' hSX' _ _ hb ha)) hab
  · rw [← hX₂.isFibreClass.natural _ x (PathConnectedSpace.somePath ((φ.comp A) (1, 1)) x),
      circleHom_mulEquivOfPath, h0, ← circleHom_comp]
    exact (circleHom_comp_of_eq (GX.comp φ) A hA1 firstCircle).trans (hAv ▸ hkill)
  · have hyF : y ∈ frontier X := by rcases hy with rfl | rfl <;> assumption
    obtain ⟨ψ, hψ, hψy⟩ := hX.exists_frontierChart (x := ⟨y, hsubX hyF⟩) hyF
    refine hnt (ψ (1, 1)) (MonoidHom.ext fun v => ?_)
    obtain ⟨w, rfl⟩ := hsurj ψ hψ v
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective w
    exact circleHom_eq_one_of_lift GX (γ.map ψ.continuous)
      (s := {x : X | x.1 ∈ connectedComponentIn (frontier X) y}) (fun u => by
        show ((ψ (γ u) : X) : EuclideanSpace ℝ (Fin 3)) ∈ connectedComponentIn (frontier X) y
        have h := hψ.range_eq.subset (mem_image_of_mem Subtype.val (mem_range_self (γ u)))
        rwa [hψy] at h) hθ hθe

end IsSeifertMatched

end LowDimensionalTopology.Tower
