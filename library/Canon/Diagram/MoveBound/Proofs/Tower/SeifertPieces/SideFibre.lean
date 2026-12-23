/-
The fibre of a level with two tori and a cone, and the piece left by a band.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandPiece
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.CommutativeLevel
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Cut
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.LevelTori
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SpaceHomology
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Jordan.SimpleLoopPeriod

/-!
# The fibre beside a cone

In a level with more than one torus whose group is not commutative a central class that runs as a
simple loop in a torus is the fibre or its inverse, so a second fibre class is the first or its
inverse and has the same orders.  If those orders have their least common multiples and there are
two tori, a band leaves a solid torus.

## Main results

* `LowDimensionalTopology.Tower.IsSeifertLevel.exists_borderedGroup_sideFibre`: the fibre class is that of
  the bordered group up to sign.
* `LowDimensionalTopology.Tower.IsSeifertLevel.eq_or_eq_inv_of_not_commute`: the fibre is unique.
* `LowDimensionalTopology.Tower.IsSeifertBand.nonempty_solidTorus_seifertCut`: what a band leaves.
-/

open Set Topology
open scoped unitInterval Real
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)
open LowDimensionalTopology.SeifertBordered

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A simple loop of the torus that is a power of a class is that class or its inverse. -/
theorem eq_one_or_neg_one_of_torus_loop {z w : Circle} (l : Path (z, w) (z, w))
    (hs : InjOn l {s | (s : ℝ) < 1}) (hne : fromPath (qmk l) ≠ 1)
    {u : FundamentalGroup (Circle × Circle) (z, w)} {j : ℤ} (hu : fromPath (qmk l) = u ^ j) :
    j = 1 ∨ j = -1 := by
  obtain ⟨Γ₁, hΓ₁⟩ := Circle.exists_lift_exp (l.map continuous_fst)
  obtain ⟨Γ₂, hΓ₂⟩ := Circle.exists_lift_exp (l.map continuous_snd)
  set E := FundamentalGroup.torusEquiv z w
  set p := (E u).1.toAdd
  set q := (E u).2.toAdd
  have hE : E (fromPath (qmk l)) = (.ofAdd (j * p), .ofAdd (j * q)) := by
    rw [hu, map_zpow]
    exact Prod.ext (Multiplicative.toAdd.injective (by simp [p, mul_comm]))
      (Multiplicative.toAdd.injective (by simp [q, mul_comm]))
  obtain ⟨h1, h2⟩ := (FundamentalGroup.torusEquiv_apply_eq_iff l Γ₁ Γ₂ hΓ₁ hΓ₂ _ _).1 hE
  have hj : j ≠ 0 := fun h => hne (by rw [hu, h, zpow_zero])
  have hμ : ((p : ℂ) + q * Complex.I) ≠ 0 := fun h => by
    have hp : p = 0 := by simpa using congrArg Complex.re h
    have hq : q = 0 := by simpa using congrArg Complex.im h
    refine hne (E.injective ?_)
    rw [hE, hp, hq, map_one, mul_zero]
    rfl
  have hπ := Real.two_pi_pos
  let pr : ℝ → I := projIcc 0 1 zero_le_one
  let c : ℝ → ℂ := fun s =>
    ((Γ₁ (pr s) / (2 * π) : ℝ) : ℂ) + (Γ₂ (pr s) / (2 * π) : ℝ) * Complex.I
  refine Jordan.eq_one_or_neg_one_of_simple_loop (c := c) (p := p) (q := q)
    (Continuous.continuousOn (by fun_prop)) rfl hμ hj ?_ fun s hs' t ht m n e => ?_
  · have e1 : Γ₁ 1 / (2 * π) = Γ₁ 0 / (2 * π) + j * p := by
      rw [h1, add_div, mul_div_cancel_right₀ _ hπ.ne']; push_cast; ring
    have e2 : Γ₂ 1 / (2 * π) = Γ₂ 0 / (2 * π) + j * q := by
      rw [h2, add_div, mul_div_cancel_right₀ _ hπ.ne']; push_cast; ring
    simp only [c, pr, projIcc_left, projIcc_right]
    show ((Γ₁ 1 / (2 * π) : ℝ) : ℂ) + (Γ₂ 1 / (2 * π) : ℝ) * Complex.I =
      ((Γ₁ 0 / (2 * π) : ℝ) : ℂ) + (Γ₂ 0 / (2 * π) : ℝ) * Complex.I + _
    rw [e1, e2]
    push_cast
    ring
  · have hre := congrArg Complex.re e
    have him := congrArg Complex.im e
    simp only [c, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
      Complex.intCast_im, mul_zero, mul_one, add_zero, zero_add, sub_zero] at hre him
    have key : ∀ (Γ : C(I, ℝ)) (a b : I) (m : ℤ), Γ a / (2 * π) = Γ b / (2 * π) + m →
        Circle.exp (Γ a) = Circle.exp (Γ b) := fun Γ a b m h =>
      Circle.exp_eq_exp.2 ⟨m, by field_simp at h; linarith⟩
    have hl : l (pr s) = l (pr t) := Prod.ext
      ((hΓ₁ _).symm.trans ((key Γ₁ _ _ m hre).trans (hΓ₁ _)))
      ((hΓ₂ _).symm.trans ((key Γ₂ _ _ n him).trans (hΓ₂ _)))
    have hval : ∀ {r : ℝ}, r ∈ Ico (0 : ℝ) 1 → (pr r : ℝ) = r := fun hr => by
      simp [pr, projIcc_of_mem _ (Ico_subset_Icc_self hr)]
    have := hs (show (pr s : ℝ) < 1 from (hval hs').symm ▸ hs'.2)
      (show (pr t : ℝ) < 1 from (hval ht).symm ▸ ht.2) hl
    rw [← hval hs', this, hval ht]

variable {t t' : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
  {h h₂ : ∀ x : X, FundamentalGroup X x}

namespace IsSeifertLevel

/-- In the group with the tori of a level the class of the fibre is the fibre or its inverse,
unless the group is commutative. -/
theorem map_eq_fibre_or_inv (hX : IsSeifertLevel t X h) (hne : ¬ IsConnected (frontier X))
    {x₀ : X} {r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {φ : Fin n → C(Circle × Circle, X)}
    (e : FundamentalGroup X x₀ ≃* BorderedGroup true 0 n α β) (hn : 2 ≤ n) (hα : ∀ i, 2 ≤ α i)
    (hφ : ∀ i, IsClosedEmbedding (φ i))
    (hfr : ∀ i, Subtype.val '' range (φ i) ⊆ frontier X)
    (hcomp : ∀ i a, connectedComponentIn (frontier X) (φ i a : EuclideanSpace ℝ (Fin 3)) =
      Subtype.val '' range (φ i))
    (hper : ∀ i, ∃ p : Path (φ i (1, 1)) x₀, (FundamentalGroup.map (φ i) (1, 1)).range.map
      (e.toMonoidHom.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom) = peripheralSubgroup i)
    (hcomm : ∃ a b : FundamentalGroup X x₀, ¬ Commute a b) :
    e (h x₀) = fibre ∨ e (h x₀) = fibre⁻¹ := by
  obtain ⟨a₀, b₀, hab⟩ := hcomm
  have hL : IsLarge true 0 n α := by
    refine ⟨by omega, hα, nofun, nofun, fun _ _ => ?_, fun _ _ h1 => absurd h1 (by omega)⟩
    by_contra hsmall
    obtain rfl : n = 2 := by omega
    obtain rfl : r = 0 := by omega
    exact hab (e.injective (by rw [map_mul, map_mul]; exact commute_of_annulus _ _))
  have hT := isToralPiece_of_not_isConnected_frontier hX.polyhedron.isCompact hX.isConnected
    hX.isIrreducible hX.isManifold hX.tori hne
  let k : Fin n := ⟨0, by omega⟩
  obtain ⟨p, hp⟩ := hper k
  set P := fundamentalGroupMulEquivOfPath p
  have hinj : Function.Injective (FundamentalGroup.map (φ k) (1, 1)) :=
    hX.injective_map_torus hT (hφ k).isEmbedding (hcomp k (1, 1)).symm
  obtain ⟨l, hl, hsimple, hlh⟩ :=
    hX.isFibreClass.exists_loop (φ k (1, 1)) (hfr k (mem_image_of_mem _ (mem_range_self _)))
  have hlr : ∀ u, l u ∈ range (φ k) := fun u => by
    obtain ⟨q, hq, he⟩ : ((l u : X) : EuclideanSpace ℝ (Fin 3)) ∈ Subtype.val '' range (φ k) := by
      rw [← hcomp k (1, 1)]
      exact (isPreconnected_range (continuous_subtype_val.comp l.continuous))
        |>.subset_connectedComponentIn ⟨0, congrArg Subtype.val l.source⟩
          (range_subset_iff.2 hl) ⟨u, rfl⟩
    exact Subtype.ext he ▸ hq
  choose c hc using hlr
  let l' : Path ((1, 1) : Circle × Circle) (1, 1) :=
    ⟨⟨c, (hφ k).isEmbedding.continuous_iff.2 (l.continuous.congr fun u => (hc u).symm)⟩,
      (hφ k).injective ((hc 0).trans l.source), (hφ k).injective ((hc 1).trans l.target)⟩
  have hs' : InjOn l' {s | (s : ℝ) < 1} := fun u hu v hv huv =>
    hsimple hu hv (by rw [← hc u, ← hc v]; exact congrArg (φ k) huv)
  have hmap : FundamentalGroup.map (φ k) (1, 1) (fromPath (qmk l')) = h (φ k (1, 1)) := by
    rw [← hlh]
    exact congrArg fromPath (congrArg qmk (Path.ext (funext fun u => hc u)))
  have heq : e (h x₀) = e (P (FundamentalGroup.map (φ k) (1, 1) (fromPath (qmk l')))) := by
    rw [hmap, hX.isFibreClass.natural]
  obtain ⟨a, q, haq⟩ := mem_peripheralSubgroup.1
    (show e (h x₀) ∈ peripheralSubgroup k from hp ▸ ⟨_, ⟨_, rfl⟩, heq.symm⟩)
  obtain rfl : a = 0 := hL.exponent_eq_zero (x := e (h x₀)) (y := 1) (j := k) (q := q)
    (by rw [← haq]; simp) ⟨fun v hv b => by
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hv
      obtain ⟨b, rfl⟩ := e.surjective b
      rw [← map_inv, ← map_zpow, ← map_mul, ← map_mul, ← conj_zpow,
        hX.commute_fibreClass x₀ b, mul_inv_cancel_right, map_zpow]
      exact zpow_mem (Subgroup.mem_zpowers _) _⟩
  rw [zpow_zero, one_mul] at haq
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ :
      (fibre : BorderedGroup true 0 n α β) ∈ (FundamentalGroup.map (φ k) (1, 1)).range.map
        (e.toMonoidHom.comp P.toMonoidHom) :=
    hp.symm ▸ mem_peripheralSubgroup.2 ⟨0, 1, by simp⟩
  have hpow : fromPath (qmk l') = u ^ q := hinj (P.injective (e.injective (by
    rw [← heq, ← haq, map_zpow, map_zpow, map_zpow]
    exact congrArg (· ^ q) hu.symm)))
  have hne1 : fromPath (qmk l') ≠ 1 := fun h1 => hX.isFibreClass.infinite (φ k (1, 1)) (by
    rw [← hmap, h1, map_one]
    exact IsOfFinOrder.one)
  rcases eq_one_or_neg_one_of_torus_loop l' hs' hne1 hpow with rfl | rfl
  · exact .inl (by rw [← haq, zpow_one])
  · exact .inr (by rw [← haq, zpow_neg_one])

/-- **The group of a level with more than one torus that is not commutative**: the cones have
pairwise coprime orders and the fibre class generates what the fibre does. -/
theorem exists_borderedGroup_sideFibre (hX : IsSeifertLevel t X h)
    (hne : ¬ IsConnected (frontier X))
    (hcomm : ∃ (x : X) (a b : FundamentalGroup X x), ¬ Commute a b) (x₀ : X) :
    ∃ (r m : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ) (φ : Fin (m + 1) → C(Circle × Circle, X))
      (e : FundamentalGroup X x₀ ≃* BorderedGroup true 0 (m + 1) α β),
      0 < m ∧ (∀ i, 2 ≤ α i) ∧ (∀ i, IsCoprime (α i : ℤ) (β i)) ∧
      (Pairwise fun i k => Nat.Coprime (α i) (α k)) ∧
      (∀ i, IsClosedEmbedding (φ i)) ∧
      (Pairwise fun i k => Disjoint (range (φ i)) (range (φ k))) ∧
      (∀ i a, connectedComponentIn (frontier X) (φ i a : EuclideanSpace ℝ (Fin 3)) =
        Subtype.val '' range (φ i)) ∧
      (∀ x ∈ frontier X, ∃ i, x ∈ Subtype.val '' range (φ i)) ∧
      (∀ i, ∃ p : Path (φ i (1, 1)) x₀, (FundamentalGroup.map (φ i) (1, 1)).range.map
        (e.toMonoidHom.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom) =
          peripheralSubgroup i) ∧
      Subgroup.zpowers (e (h x₀)) = Subgroup.zpowers fibre ∧
      (m = 1 → 0 < r) := by
  obtain ⟨r, n, α, β, φ, e, hn, hα, hco, hφ, hd, hfr, hcomp, hcover, hper, -⟩ :=
    exists_levelTori hX hne x₀
  obtain ⟨x, a, b, hab⟩ := hcomm
  have := isPathConnected_iff_pathConnectedSpace.1 hX.isPathConnected
  let P := fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x x₀)
  have hab₀ : ¬ Commute (P a) (P b) := fun hc =>
    hab (P.injective (by rw [map_mul, map_mul]; exact hc))
  have hcov : ⋃ i, range (φ i) = Canon.manifoldBoundary 3 X := by
    rw [hX.manifoldBoundary_eq]
    refine subset_antisymm (iUnion_subset fun i z hz => hfr i (mem_image_of_mem _ hz))
      fun z hz => ?_
    obtain ⟨i, w, hw, hwz⟩ := hcover z hz
    exact mem_iUnion.2 ⟨i, Subtype.ext hwz ▸ hw⟩
  obtain ⟨-, -, hcop⟩ := planar_of_borderedGroup hX.polyhedron.isCompact hX.isConnected
    hX.isManifold (fun h => absurd h (by decide)) (fun i => by have := hα i; omega) φ hφ hd hcov e
    hper
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨r, m, α, β, φ, e, by omega, hα, hco, hcop, hφ, hd, hcomp, hcover, hper, ?_,
    fun hm => ?_⟩
  · rcases hX.map_eq_fibre_or_inv hne e hn hα hφ hfr hcomp hper ⟨_, _, hab₀⟩ with he | he <;>
      rw [he]
    rw [Subgroup.zpowers_inv]
  · subst hm
    refine Nat.pos_of_ne_zero fun hr => ?_
    subst hr
    exact hab₀ (e.injective (by rw [map_mul, map_mul]; exact commute_of_annulus _ _))

/-- **Beside a cone the fibre is unique.** -/
theorem eq_or_eq_inv_of_not_commute (hX : IsSeifertLevel t X h) (hX₂ : IsSeifertLevel t' X h₂)
    (hne : ¬ IsConnected (frontier X))
    (hcomm : ∃ (x : X) (a b : FundamentalGroup X x), ¬ Commute a b) :
    (∀ x, h₂ x = h x) ∨ ∀ x, h₂ x = (h x)⁻¹ := by
  obtain ⟨x₀, a₀, b₀, hab⟩ := hcomm
  obtain ⟨r, n, α, β, φ, e, hn, hα, -, hφ, -, hfr, hcomp, -, hper, -⟩ :=
    exists_levelTori hX hne x₀
  have key : ∀ (s : ℕ) (h' : ∀ x : X, FundamentalGroup X x), IsSeifertLevel s X h' →
      e (h' x₀) = fibre ∨ e (h' x₀) = fibre⁻¹ := fun s h' hX' =>
    hX'.map_eq_fibre_or_inv hne e hn hα hφ hfr hcomp hper ⟨a₀, b₀, hab⟩
  have hnat : ∀ h' : ∀ x : X, FundamentalGroup X x, IsFibreClass X h' → h' x₀ = h x₀ →
      ∀ x, h' x = h x := fun h' hh' he x => by
    have := hX.isPathConnected
    have := isPathConnected_iff_pathConnectedSpace.1 this
    let γ := PathConnectedSpace.somePath x₀ x
    rw [← hh'.natural x₀ x γ, ← hX.isFibreClass.natural x₀ x γ, he]
  have h₂₀ : h₂ x₀ = h x₀ ∨ h₂ x₀ = (h x₀)⁻¹ := by
    rcases key t h hX with e1 | e1 <;> rcases key t' h₂ hX₂ with e2 | e2
    exacts [.inl (e.injective (e2.trans e1.symm)),
      .inr (e.injective (by rw [e2, map_inv, e1])),
      .inr (e.injective (by rw [e2, map_inv, e1, inv_inv])),
      .inl (e.injective (e2.trans e1.symm))]
  rcases h₂₀ with h0 | h0
  · exact .inl (hnat h₂ hX₂.isFibreClass h0)
  · refine .inr fun x => ?_
    have := hX.isPathConnected
    have := isPathConnected_iff_pathConnectedSpace.1 this
    let γ := PathConnectedSpace.somePath x₀ x
    rw [← hX₂.isFibreClass.natural x₀ x γ, h0, map_inv, hX.isFibreClass.natural x₀ x γ]

end IsSeifertLevel

/-- A fibre class and its inverse have the same orders. -/
theorem fibreOrders_eq_of_forall_eq_inv (he : ∀ x, h₂ x = (h x)⁻¹) :
    fibreOrders h₂ = fibreOrders h := by
  simp only [fibreOrders, he, Subgroup.zpowers_inv]

/-- **What a band leaves is a solid torus** when there are two tori and the orders have their
least common multiples. -/
theorem IsSeifertBand.nonempty_solidTorus_seifertCut {β : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {B : ℕ} (hX : IsSeifertLevel t X h) (hb : IsSeifertBand X h β)
    (hP : IsPolyhedronWith B (seifertCut X β))
    (htwo : ∀ y ∈ frontier X, y ∈ connectedComponentIn (frontier X) (β (1, 0, 0)) ∪
      connectedComponentIn (frontier X) (β (1, 1, 0)))
    (hlcm : ∀ a ∈ fibreOrders h, ∀ b ∈ fibreOrders h, Nat.lcm a b ∈ fibreOrders h) :
    IsConnected (frontier (seifertCut X β)) ∧ Nonempty (seifertCut X β ≃ₜ Canon.SolidTorus) := by
  obtain ⟨h₁, hh₁, hi⟩ :=
    hb.exists_isFibreClass_seifertCut hX (hb.isTopologicalManifold_seifertCut hX)
  have hXc := hX.polyhedron.isCompact
  have hX₁ : IsSeifertLevel B (seifertCut X β) h₁ :=
    ⟨hP, hb.isConnected_seifertCut hXc hX.isConnected, hb.isIrreducible_seifertCut hX,
      hb.isTopologicalManifold_seifertCut hX, hb.tori_seifertCut hX, hh₁⟩
  obtain ⟨Φ, -, hsub, hcover, -⟩ := hb.exists_joined_torus hX
  have hc : IsConnected (frontier (seifertCut X β)) := by
    rw [Subset.antisymm (fun y hy => (hcover hy).resolve_right fun h => h.2 (htwo y h.1)) hsub]
    exact isConnected_range Φ.continuous
  refine ⟨hc, (hX₁.toral_or_solidTorus hc).resolve_left ?_⟩
  rintro ⟨hT, ⟨S⟩⟩
  obtain ⟨a, b, ha, hb', hab⟩ := hX₁.exists_lcm_notMem_fibreOrders hc hT S
  rw [fibreOrders_seifertCut hX hb hi] at ha hb' hab
  exact hab (hlcm a ha b hb')

end LowDimensionalTopology.Tower
