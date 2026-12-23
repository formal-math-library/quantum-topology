/-
An annulus split has a strand that is homotopic into the surface.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.Strands
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Peripheral.Neighbours
import Canon.Lemmas.Surface.PuncturedBasis.Words

/-!
# The strand of an annulus split

When the surface of a split is an annulus and the periods of the torus are malnormal, one of the
two segments across the annuli of the torus is homotopic with fixed ends into the surface, and
then so is every path of that annulus of the torus with ends on the surface.

## Main results

* `CyclicSurgery.exists_homotopic_of_spanning`: paths of an annulus with ends on its rims.
* `CyclicSurgery.Split.loop_one_eq_or_eq_inv`: the group of an annulus surface.
* `CyclicSurgery.Split.exists_segment_homotopic`: the strand.
-/

open Set Function Topology Surface FundamentalGroup Real
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery

/-- The identity path of the interval. -/
def unitPath : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩

/-- **Paths of an annulus with ends on the rims.**  If the rims lie in a set and one segment
across is homotopic with fixed ends into it, so is every path with ends on the rims. -/
theorem exists_homotopic_of_spanning {X : Type*} [TopologicalSpace X] (ψ : C(Circle × I, X))
    {Z : Set X} (hrim : ∀ u e, (e = (0 : I) ∨ e = 1) → ψ (u, e) ∈ Z)
    {ρσ : Path (ψ ((1 : Circle), 0)) (ψ (1, 1))} (hρσ : ∀ t, ρσ t ∈ Z)
    (hσ : (((Path.refl (1 : Circle)).prod unitPath).map ψ.continuous).Homotopic ρσ)
    {p q : Circle × I} (η : Path p q) (hp : p.2 = 0 ∨ p.2 = 1) (hq : q.2 = 0 ∨ q.2 = 1) :
    ∃ ρ : Path (ψ p) (ψ q), (∀ t, ρ t ∈ Z) ∧ (η.map ψ.continuous).Homotopic ρ := by
  let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
  have hprod : ∀ {u v : Circle} {i j : I} (η : Path (u, i) (v, j)) (α : Path u v) (β : Path i j),
      (η.map continuous_fst).Homotopic α → η.Homotopic (α.prod β) := fun η α β hα => by
    have e : η = (η.map continuous_fst).prod (η.map continuous_snd) := Path.ext rfl
    rw [e]
    exact ⟨Path.Homotopic.prodHomotopy hα.some (SimplyConnectedSpace.paths_homotopic _ β).some⟩
  -- upwards
  have hup : ∀ {u v : Circle} (η : Path (u, (0 : I)) (v, 1)),
      ∃ ρ : Path (ψ (u, 0)) (ψ (v, 1)), (∀ t, ρ t ∈ Z) ∧ (η.map ψ.continuous).Homotopic ρ := by
    intro u v η
    let α : Path u v := η.map continuous_fst
    let γ : Path v (1 : Circle) := PathConnectedSpace.somePath v 1
    let h₁ : Path (u, (0 : I)) ((1 : Circle), 0) := (α.trans γ).prod (Path.refl 0)
    let h₂ : Path ((1 : Circle), (1 : I)) (v, 1) := γ.symm.prod (Path.refl 1)
    let mid : Path ((1 : Circle), (0 : I)) ((1 : Circle), 1) := (Path.refl 1).prod unitPath
    have hη : η.Homotopic (h₁.trans (mid.trans h₂)) := by
      rw [Path.trans_prod_eq_prod_trans, Path.trans_prod_eq_prod_trans]
      refine hprod η _ _ (Path.Homotopic.Quotient.eq.1 ?_)
      show qmk α = _
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
        Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl]
    refine ⟨(h₁.map ψ.continuous).trans (ρσ.trans (h₂.map ψ.continuous)), fun t => ?_, ?_⟩
    · have : range ((h₁.map ψ.continuous).trans (ρσ.trans (h₂.map ψ.continuous))) ⊆ Z := by
        rw [Path.trans_range, Path.trans_range]
        refine union_subset ?_ (union_subset (range_subset_iff.2 hρσ) ?_)
        · rintro _ ⟨t, rfl⟩
          exact hrim _ _ (.inl rfl)
        · rintro _ ⟨t, rfl⟩
          exact hrim _ _ (.inr rfl)
      exact this (mem_range_self t)
    · refine (hη.map ψ).trans ?_
      rw [Path.map_trans, Path.map_trans]
      exact .hcomp (.refl _) (.hcomp hσ (.refl _))
  obtain ⟨u, i⟩ := p
  obtain ⟨v, j⟩ := q
  have hflat : i = j → ∃ ρ : Path (ψ (u, i)) (ψ (v, j)),
      (∀ t, ρ t ∈ Z) ∧ (η.map ψ.continuous).Homotopic ρ := by
    rintro rfl
    exact ⟨((η.map continuous_fst).prod (Path.refl i)).map ψ.continuous,
      fun t => hrim _ _ hp, (hprod η _ _ (.refl _)).map ψ⟩
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact hflat rfl
  · exact hup η
  · obtain ⟨ρ, hρ, h⟩ := hup η.symm
    refine ⟨ρ.symm, fun t => hρ _, ?_⟩
    have := h.symm₂
    rwa [Path.map_symm, Path.symm_symm] at this
  · exact hflat rfl

namespace Split

variable {M : Type} [TopologicalSpace M] (S : Split M) [PathConnectedSpace S.surface]
  (x₀ : S.surface)

/-- **The group of an annulus surface.**  It is abelian and not trivial, and the two circles
give one element up to inversion. -/
theorem loop_one_eq_or_eq_inv (hnum : S.num = 1) (hg : IsOfType S.surface 0 (2 * S.num) 0)
    (hb : ∀ y : S.surface, ¬ IsPlanarAt y ↔ ∃ l u, S.circle l u = y) :
    (∀ a b : FundamentalGroup S.surface x₀, a * b = b * a) ∧
      Nontrivial (FundamentalGroup S.surface x₀) ∧
      (S.loop x₀ 1 = S.loop x₀ 0 ∨ S.loop x₀ 1 = (S.loop x₀ 0)⁻¹) := by
  have hm : 2 * S.num = 1 + 1 := by omega
  obtain ⟨Φ, hΦ⟩ := S.exists_pairBasis (l := 1) hg hb hm x₀
  let z : FreeGroup ((Fin 0 ⊕ Fin 0) ⊕ Fin 1) := FreeGroup.of (Sum.inr 0)
  have hpow : ∀ w : FreeGroup ((Fin 0 ⊕ Fin 0) ⊕ Fin 1), ∃ n : ℤ, w = z ^ n := fun w => by
    induction w using FreeGroup.induction_on with
    | C1 => exact ⟨0, (zpow_zero z).symm⟩
    | of a =>
      rcases a with (a | a) | a
      · exact a.elim0
      · exact a.elim0
      · exact ⟨1, by rw [Fin.eq_zero a, zpow_one]⟩
    | inv_of a ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨-n, by rw [hn, zpow_neg]⟩
    | mul a b ha hb =>
      obtain ⟨n, hn⟩ := ha
      obtain ⟨k, hk⟩ := hb
      exact ⟨n + k, by rw [hn, hk, zpow_add]⟩
  have hcomm : ∀ a b : FundamentalGroup S.surface x₀, a * b = b * a := fun a b => by
    obtain ⟨n, hn⟩ := hpow (Φ a)
    obtain ⟨k, hk⟩ := hpow (Φ b)
    exact Φ.injective (by rw [map_mul, map_mul, hn, hk]; exact zpow_mul_comm z n k)
  have hz : z ≠ 1 := FreeGroup.of_ne_one _
  refine ⟨hcomm, ⟨⟨Φ.symm z, 1, fun h => hz ?_⟩⟩, ?_⟩
  · rw [← Φ.apply_symm_apply z, h, map_one]
  obtain ⟨δ, y, hy, hΦy⟩ := hΦ (⟨0, one_pos⟩ : Fin 1).castSucc
  obtain ⟨δ', y', hy', hΦy'⟩ := hΦ (Fin.last 1)
  have e₀ : S.surfaceCircle (1 + 2 * S.num - ((⟨0, one_pos⟩ : Fin 1).castSucc : Fin (1 + 1))) =
      S.surfaceCircle 1 :=
    S.eq_surfaceCircle (fun _ => rfl) (S.circle_eq_of_modEq
      ((S.index_cases (l := 1) hm (⟨0, one_pos⟩ : Fin 1).castSucc).1.2 rfl))
  have e₁ : S.surfaceCircle (1 + 2 * S.num - (Fin.last 1 : Fin (1 + 1))) =
      S.surfaceCircle (1 + 1) :=
    S.eq_surfaceCircle (fun _ => rfl) (S.circle_eq_of_modEq
      ((S.index_cases (l := 1) hm (Fin.last 1)).2.2 rfl))
  rw [e₀] at hy
  rw [e₁] at hy'
  have hconj : ∀ {a b : FundamentalGroup S.surface x₀}, IsConj a b → a = b := fun h => by
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    rw [← hc, hcomm, inv_mul_cancel_left]
  rw [← hconj (hy.isConj (S.representsLoop_loop x₀ 0)),
    ← hconj (hy'.isConj (S.representsLoop_loop x₀ 1))]
  have hlast : peripheralWord 0 1 (Fin.last 1) = z⁻¹ := by
    rw [peripheralWord_last]
    simp [surfaceRelator, z]
  rw [hlast, inv_zpow] at hΦy'
  rw [peripheralWord_castSucc] at hΦy
  rcases Int.units_eq_one_or δ with rfl | rfl <;> rcases Int.units_eq_one_or δ' with rfl | rfl
  · exact .inr (Φ.injective (by simp [hΦy, hΦy', z]))
  · exact .inl (Φ.injective (by simp [hΦy, hΦy', z]))
  · exact .inl (Φ.injective (by simp [hΦy, hΦy', z]))
  · exact .inr (Φ.injective (by simp [hΦy, hΦy', z]))

/-- The annulus `k` of the torus in coordinates, when there are two. -/
def annulusMap (k : ℕ) : C(Circle × I, M) :=
  ⟨fun p => S.torus (p.1, Circle.exp (π * (k + p.2))), S.torus.continuous.comp (by fun_prop)⟩

/-- **The strand.** -/
theorem exists_segment_homotopic (hnum : S.num = 1) (hg : IsOfType S.surface 0 (2 * S.num) 0)
    (hb : ∀ y : S.surface, ¬ IsPlanarAt y ↔ ∃ l u, S.circle l u = y)
    (hM : TopManifold.IsTopologicalManifold 3 M)
    (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    (hinj : Function.Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀))
    (hper : Function.Injective (S.periodHom x₀))
    (hmal : ∀ h, h * S.periodHom x₀ (.ofAdd (1, 0)) * h⁻¹ ∈ (S.periodHom x₀).range →
      h ∈ (S.periodHom x₀).range) :
    ∃ (k : ℕ) (ρ : Path (S.annulusMap k (1, 0)) (S.annulusMap k (1, 1))),
      (∀ t, ρ t ∈ S.surface) ∧
      (((Path.refl (1 : Circle)).prod unitPath).map (S.annulusMap k).continuous).Homotopic ρ := by
  obtain ⟨-, -, hloop⟩ := S.loop_one_eq_or_eq_inv x₀ hnum hg hb
  obtain ⟨k, hk, δ, hδ⟩ : ∃ k, 0 < k ∧
      S.sideStrand x₀ k ∈ (S.sideIncl x₀ (decide (Odd k))).range := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    obtain ⟨ε, hε, hl⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ S.loop x₀ 0 = S.loop x₀ 1 ^ ε := by
      rcases hloop with h | h
      · exact ⟨1, .inl rfl, by rw [h, zpow_one]⟩
      · exact ⟨-1, .inr rfl, by rw [h, zpow_neg_one, inv_inv]⟩
    have htwo : S.periodHom x₀ (.ofAdd (2, 0)) ≠ 1 := fun h => by
      simpa using hper (h.trans (map_one _).symm)
    obtain ⟨-, m, n, heq, hpos⟩ := S.exists_vertical_of_conj x₀ hM h₁ h₂ hflat hinj hno hmal htwo
      (b := true) 1 (i := 0) (i' := 1) hε (by rw [one_mul, inv_one, mul_one, hl, map_zpow])
    obtain rfl : n = 0 := by
      simp only [hnum, Nat.cast_one, true_eq_decide_iff, Int.odd_iff] at hpos
      omega
    have hmem : S.globalClass x₀ (0, (1 : ℤ)) (0, (2 : ℤ)) ∈ (S.sideHom x₀ false).range := by
      refine ⟨S.sideIncl x₀ false ((S.loop x₀ 0 ^ m)⁻¹), ?_⟩
      simp only [one_mul, mul_zero, add_zero] at heq
      rw [S.sideHom_sideIncl x₀ false, ← S.sideHom_sideIncl x₀ true, map_inv, map_zpow]
      exact heq
    rcases S.eq_of_vertical_mem_range x₀ hM h₁ h₂ hflat hinj hno hmem with h | ⟨-, h⟩ | ⟨h, -⟩
    · omega
    · exact absurd h (by simp)
    · omega
  -- undo the basing along the surface
  have hcls : S.globalClass x₀ (0, (k : ℤ)) (0, ((k + 1 : ℕ) : ℤ)) =
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀ δ := by
    rw [← S.sideHom_sideStrand x₀ k, ← hδ, S.sideHom_sideIncl]
  obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective δ
  let v : C(S.surface, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let P₀ : Path x₀ (S.mark (0, (k : ℤ))) := PathConnectedSpace.somePath _ _
  let P₁ : Path x₀ (S.mark (0, ((k + 1 : ℕ) : ℤ))) := PathConnectedSpace.somePath _ _
  let ω : Path (v (S.mark (0, (k : ℤ)))) (v (S.mark (0, ((k + 1 : ℕ) : ℤ)))) :=
    { toFun := fun t => S.plane (Path.segment (lattice (0, (k : ℤ)))
        (lattice (0, ((k + 1 : ℕ) : ℤ))) t)
      continuous_toFun := S.plane.continuous.comp (Path.continuous _)
      source' := congrArg S.plane (Path.source _)
      target' := congrArg S.plane (Path.target _) }
  have hω : ω.Homotopic ((P₀.symm.trans (δ.trans P₁)).map v.continuous) := by
    refine Path.Homotopic.Quotient.eq.1 ?_
    have h : (qmk (P₀.map v.continuous)).trans ((qmk ω).trans (qmk (P₁.map v.continuous)).symm) =
        qmk (δ.map v.continuous) := by
      rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.mk_trans]
      have e : S.globalClass x₀ (0, (k : ℤ)) (0, ((k + 1 : ℕ) : ℤ)) = classThrough v x₀ ω :=
        congrArg FundamentalGroup.fromPath (congrArg qmk (Path.ext (funext fun t => by
          simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
          split_ifs <;> rfl)))
      refine Eq.trans ?_ (e.symm.trans hcls)
      simp only [classThrough, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc]
      rfl
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, ← h]
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _),
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  have hseg : ∀ t : I, S.plane (Path.segment (lattice (0, (k : ℤ)))
      (lattice (0, ((k + 1 : ℕ) : ℤ))) t) = S.annulusMap k (1, t) := fun t => by
    rw [segment_apply_eq]
    simp [plane, lattice, annulusMap, hnum]
    congr 3
    ring
  have e₀ : S.annulusMap k (1, 0) = v (S.mark (0, (k : ℤ))) := by
    rw [← hseg, Path.source]; rfl
  have e₁ : S.annulusMap k (1, 1) = v (S.mark (0, ((k + 1 : ℕ) : ℤ))) := by
    rw [← hseg, Path.target]; rfl
  refine ⟨k, ((P₀.symm.trans (δ.trans P₁)).map v.continuous).cast e₀ e₁,
    fun t => ((P₀.symm.trans (δ.trans P₁)) t).2, ?_⟩
  have h := hω.pathCast e₀ e₁
  convert h using 1
  ext t
  exact (hseg t).symm

end Split

end CyclicSurgery
