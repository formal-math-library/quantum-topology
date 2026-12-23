/-
Surgery on a tree clasper as a tangle in place of the lines of a window.
-/
import Canon.Bridge.Proofs.Clasper.RootedSlab.BranchExists
import Canon.Bridge.Proofs.Clasper.RootedSlab.LeafPlane
import Canon.Bridge.Proofs.Clasper.RootedSlab.NodeStep
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.Filling
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Window
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily

/-!
# The line model of a tree clasper

Filling the holes of the leaves and squeezing the tree into the column of one of its places
reads surgery on a tree clasper in a three-manifold as follows: the manifold contains space
without finitely many vertical lines, the solid tori lie there, and the surgery is carried by a
map of space which is the identity outside a compact part of the slab and turns the lines into a
tangle congruent to straight lines modulo box moves of twice the degree.  Each leaf may be given
any number of parallel axes; every line then belongs to one axis, and for each choice of axes the
embedding extends across the lines of the other ones.

## Main results

* `FiniteTypeFoundations.Slots.exists_lineModel`: the model.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Slots

open Clasper Clasper.TreeSurgery Clasper.RootedSlab

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Space M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The inverse of a product chart with increasing heights preserves the orientations. -/
theorem preservesAt_productChart_inv (Θ : ProductChart) (hΘ : ∀ z, 0 < deriv Θ.height z)
    (q : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.euclidean 3) Θ.inv q := by
  have h := Manifold.Orientation.PreservesAt.of_comp_right (j := Θ.map) (ψ := Θ.inv)
    (w := Θ.inv q) (Θ.preserves_map hΘ (Θ.inv q))
    (o'' := Manifold.Orientation.euclidean 3) ?_
    (Θ.contDiff_inv.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    (Θ.contDiff_map.contMDiff.mdifferentiableAt (n := ∞) (by simp))
  · rwa [Θ.map_inv] at h
  · rw [show Θ.inv ∘ Θ.map = (id : Space → Space) from funext Θ.inv_map]
    exact Manifold.Orientation.preservesAt_id _ _

/-- A point lies on one of the lines exactly when a chart of the plane with the given feet
carries its foot to one of the given points. -/
theorem mem_lineTubes_zero_iff (Θ : ProductChart) {m : ℕ} {p : Fin m → ℂ}
    (hp : ∀ i : Fin m, Θ.plane ⟨(i : ℝ) + 1, 0⟩ = p i) (v : Space) :
    v ∈ lineTubes m 0 ↔ (Θ.map v).2 ∈ range p := by
  simp only [lineTubes, mem_ofPred_eq, norm_le_zero_iff, mem_range]
  refine exists_congr fun i => ?_
  rw [show (Θ.map v).2 = Θ.plane ⟨v 0, v 1⟩ from rfl, ← hp i,
    (show Injective Θ.plane from Θ.plane.injective).eq_iff]
  simp only [lineCoord, Complex.ext_iff, Complex.zero_re, Complex.zero_im]
  constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨by linarith, h'.symm⟩

/-- **The line model of a tree clasper.**  Surgery along a connected allowable tree clasper with
`n` nodes in a three-manifold happens inside an embedded space without `m` vertical lines, where
it is carried by a map supported in the slab which turns the lines into a tangle congruent to the
straight one modulo box moves of weight `2 * (n + 1)`.  Line `i` belongs to the axis `(c i).2` of
the leaf `(c i).1` of `na` axes, and for a choice `s` of axes the embedding `E s` is defined off
the lines of the chosen ones. -/
theorem exists_lineModel {G : GraphClasper o (∅ : Set M)} (hc : IsConnected G.carrier)
    (ha : G.IsAllowable) (ht : G.numEdges + 1 = G.numLeaves + G.numNodes) {U : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (hκ : G.IsSurgeryTube U κ) (na : ℕ) :
    ∃ (m : ℕ) (c : Fin m → Fin G.numLeaves × Fin na)
      (E : (Fin G.numLeaves → Fin na) → Space → M)
      (θ ν : Fin G.numEdges × Bool → ℝ × ℂ → Space) (f : Space → Space)
      (C : Set Space) (X : Canon.SlabTangle m 0),
      (∀ s v, (∀ i, (c i).2 = s (c i).1 → lineCoord i v ≠ 0) →
        ContMDiffAt (𝓡 3) (𝓡 3) ∞ (E s) v ∧
          (Manifold.Orientation.euclidean 3).PreservesAt o (E s) v) ∧
      (∀ s, InjOn (E s) {v | ∀ i, (c i).2 = s (c i).1 → lineCoord i v ≠ 0}) ∧
      (∀ i t w, ‖w‖ < 1 →
        θ i (t, w) ∉ lineTubes m 0 ∧ ∀ s, E s (θ i (t, w)) = κ i (t, w)) ∧
      IsTubeExchange (Manifold.Orientation.euclidean 3) θ ν f ∧
      IsCompact C ∧ (∀ v ∈ C, v 2 ∈ Ioo (0 : ℝ) 1) ∧ (∀ v ∉ C, f v = v) ∧
      (∀ i, X.toFun i '' Icc 0 1 =
        f '' ((Canon.SlabTangle.straight m 0).toFun i '' Icc 0 1)) ∧
      X.IsCongruent (2 * (G.numNodes + 1)) (Canon.SlabTangle.straight m 0) := by
  classical
  obtain ⟨W, _, _, _, _, oW, L, T, N, κ', ee, O, q, hT, hS, hn, hκ', hO, hOd, hLO, hq, hqi,
    hqκ⟩ := exists_filling hc ha ht hκ na
  obtain ⟨ι, Vc, _, S, ends, hC, htube, hN, hF⟩ := T.exists_placeSystem hT hS hκ'
  choose F hF1 hF2 hF3 using hF
  obtain ⟨x, hx⟩ := hC.exists_isFree
  obtain ⟨τ, Z, f₀, Ψ, hpic, -, htau, hline⟩ :=
    PlaceSystem.hasBranchPicture_of_join hC hF1 hF2 hF3
      (fun hA hB _ _ tw _σ a b c => RootedSlab.exists_node hA hB tw a b c) hx
  obtain ⟨ν₀, S₀, hex, hS₀⟩ := id hpic.exchange
  -- the chart of the root, moved back by the isotopy
  set P := leafPlaneSection
  set box : Set (ℝ × ℂ) := Ioo (-(96 / 100)) (96 / 100) ×ˢ P
  have hbox : ∀ p ∈ box, p ∈ diskLeafDomain ∧ |p.1| < 96 / 100 := fun p hp =>
    ⟨RootedSlab.mem_diskLeafDomain ((abs_lt.2 hp.1).trans (by norm_num)) hp.2, abs_lt.2 hp.1⟩
  set j : ℝ × ℂ → W := Ψ.invFun 1 ∘ S.chart x
  have hj : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ j box :=
    (Ψ.contMDiff_inv 1).comp_contMDiffOn
      ((S.contMDiffOn_chart x).mono fun p hp => (hbox p hp).1)
  have hjinj : InjOn j box := fun p hp p' hp' e =>
    S.injOn_chart x (hbox p hp).1 (hbox p' hp').1 ((Ψ.symm.diffeo 1).injective e)
  have hΨor : oW.Preserves oW (Ψ.symm.diffeo 1) :=
    oW.preserves_of_diffeomorph_family (fun t => Ψ.symm.diffeo t) Ψ.symm.contMDiff_toFun
      Ψ.symm.diffeo_zero 1
  have hD : IsOpen diskLeafDomain :=
    isOpen_chartDomain (nl := 0) (nd := 1) (nn := 0) (Sum.inr (Sum.inl 0))
  have hjor : ∀ p ∈ box, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt oW j p := fun p hp =>
    Manifold.Orientation.PreservesAt.comp (hΨor _) (S.preservesAt_chart x p (hbox p hp).1)
      ((Ψ.symm.diffeo 1).mdifferentiable (by simp) _)
      (((S.contMDiffOn_chart x).contMDiffAt
        (hD.mem_nhds (hbox p hp).1)).mdifferentiableAt (by simp))
  -- the points under the lines
  set P₀ : Finset ℂ := hpic.finite.toFinset ∪ F x
  have hP₀ : ∀ ζ, ζ ∈ P₀ ↔ ζ ∈ Z ∪ (F x : Set ℂ) := fun ζ => by simp [P₀]
  have hFhole : ∀ ζ ∈ F x, ζ ∈ hole := fun ζ hζ => by
    refine ⟨?_, ?_⟩
    · have := (norm_sub_le ζ 1).trans (add_le_add (hF1 x ζ hζ).le norm_one.le)
      linarith
    · linarith [(le_abs_self _).trans (Complex.abs_re_le_norm ζ), hF1 x ζ hζ]
  have hP₀P : ∀ ζ ∈ P₀, ζ ∈ P := fun ζ hζ => by
    rcases (hP₀ ζ).1 hζ with hζ | hζ
    · exact column_snd_mem (q := (0, ζ)) ⟨by norm_num, Or.inr (hpic.subset_band hζ)⟩
    · refine column_snd_mem (q := (0, ζ)) ⟨by norm_num, Or.inl ?_⟩
      linarith [(hFhole ζ hζ).1]
  -- the chart on the whole model
  obtain ⟨J, ht', R, hJs, hJi, hJo, hJq, hRi, hRA, ht''⟩ :=
    exists_ballChart_eqOn (a := 96 / 100) (h := 95 / 100) (by norm_num) (by norm_num)
      isOpen_leafPlaneSection starConvex_leafPlaneSection
      (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) hj hjinj hjor
      (A := Prod.snd '' S₀ ∪ (P₀ : Set ℂ))
      ((hex.isCompact.image continuous_snd).union P₀.finite_toSet.isCompact)
      (union_subset (image_subset_iff.2 fun p hp => column_snd_mem (hS₀ hp)) hP₀P)
  have hJS₀ : ∀ p ∈ S₀, J p = j p := fun p hp => by
    rw [(hJq p).1, ht'' (show p.1 ∈ Icc (-(95 / 100 : ℝ)) (95 / 100) from
      abs_le.1 (hS₀ hp).1.le), hRA (Or.inl (mem_image_of_mem _ hp))]
    rfl
  have hJL : ∀ p, J p ∈ L ↔ p.2 ∈ P₀ := fun p => by
    obtain ⟨e, hm⟩ := hJq p
    rw [e]
    refine (hline _ (hbox _ hm).1 (hbox _ hm).2).trans
      ((hP₀ _).symm.trans ⟨fun h => ?_, fun h => ?_⟩)
    · have h' : R (R p.2) = R p.2 := hRA (Or.inr h)
      rw [← hRi h']
      exact h
    · show R p.2 ∈ P₀
      rw [hRA (Or.inr h)]
      exact h
  -- the slab chart
  set m := P₀.card
  set p : Fin m → ℂ := fun i => (P₀.equivFin.symm i : ℂ)
  have hp : Injective p := Subtype.val_injective.comp P₀.equivFin.symm.injective
  have hpP₀ : ∀ ζ, ζ ∈ range p ↔ ζ ∈ P₀ := fun ζ =>
    ⟨fun ⟨i, hi⟩ => hi ▸ (P₀.equivFin.symm i).2, fun h => ⟨P₀.equivFin ⟨ζ, h⟩, by simp [p]⟩⟩
  obtain ⟨Θ, hΘ, hfeet⟩ := exists_productChart_affine false hp
  have hΘh : ∀ z, 0 < deriv Θ.height z := fun z => by
    rw [show (Θ.height : ℝ → ℝ) = fun z => 2 * z - 1 from funext fun z => by simpa using hΘ z]
    simp
  have hZ : range p ⊆ Z ∪ hole ∪ outer := fun ζ hζ => by
    rcases (hP₀ ζ).1 ((hpP₀ ζ).1 hζ) with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (hFhole ζ h))
  obtain ⟨X, hX⟩ := hpic.exists_isPicture Θ hfeet hZ
  have hcong := hpic.congruent Θ m p X hZ
    (fun ζ h => (hpP₀ ζ).2 ((hP₀ ζ).2 (Or.inl h))) hX
  rw [hn] at hcong
  -- the indices of the solid tori
  have hbr := PlaceSystem.branch_eq_univ hC hx
  let e : Fin T.numEdges × Bool ≃ S.branch x :=
    ends.symm.trans ((Equiv.Set.univ ι).symm.trans (Equiv.setCongr hbr.symm))
  have he : ∀ z, ((e z : S.branch x) : ι) = ends.symm z := fun _ => rfl
  -- the exchange in space
  have hexch : IsTubeExchange (Manifold.Orientation.euclidean 3)
      (fun i => Θ.inv ∘ τ (e (ee i))) (fun i => Θ.inv ∘ ν₀ (e (ee i)))
      (Θ.inv ∘ f₀ ∘ Θ.map) := by
    have hinj : Injective Θ.inv := LeftInverse.injective Θ.map_inv
    have h1 := hex.exchange.map hex.isClosed_cores hex.isCompact hex.apply_of_notMem
      Θ.contDiff_inv.contMDiff hinj fun p => preservesAt_productChart_inv Θ hΘh p
    have hf : extend Θ.inv (Θ.inv ∘ f₀) id = Θ.inv ∘ f₀ ∘ Θ.map := funext fun v => by
      conv_lhs => rw [← Θ.inv_map v]
      exact hinj.extend_apply _ _ _
    rw [hf] at h1
    exact IsTubeExchange.reindex (ee.trans e) h1
  -- the axis of a line
  have hlineL : ∀ (i : Fin m) v, lineCoord i v = 0 → J (Θ.map v) ∈ L := fun i v hv => by
    obtain ⟨k, hk⟩ := (mem_lineTubes_zero_iff Θ hfeet v).1 ⟨i, by simp [hv]⟩
    exact (hJL _).2 ((hpP₀ _).1 ⟨k, hk⟩)
  have hcls : ∀ i : Fin m, ∃ a, ∀ v, lineCoord i v = 0 → J (Θ.map v) ∈ O a := by
    intro i
    set A : Set Space := {v | lineCoord i v = 0}
    have hv₀ : (!₂[(i : ℝ) + 1, 0, 0] : Space) ∈ A := by
      simp [A, lineCoord, Complex.ext_iff]
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hLO (hlineL i _ hv₀))
    refine ⟨a, fun v hv => ?_⟩
    have hA : IsPreconnected A := by
      refine Convex.isPreconnected (convex_iff_forall_pos.2 fun x hx y hy a b _ _ hab => ?_)
      simp only [A, mem_ofPred_eq, lineCoord, Complex.ext_iff, Complex.zero_re,
        Complex.zero_im] at hx hy ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨by linear_combination a * hx.1 + b * hy.1 + ((i : ℝ) + 1) * hab,
        by linear_combination a * hx.2 + b * hy.2⟩
    refine (hA.image _ (hJs.continuous.comp Θ.contDiff_map.continuous).continuousOn)
      |>.subset_left_of_subset_union (hO a) (v := ⋃ b ∈ ({a}ᶜ : Set _), O b)
        (isOpen_biUnion fun b _ => hO b) ?_ ?_ ⟨_, mem_image_of_mem _ hv₀, ha⟩
        (mem_image_of_mem _ hv)
    · exact disjoint_left.2 fun x hx hx' => by
        obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hx'
        exact disjoint_left.1 (hOd a b (Ne.symm hb)) hx hxb
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨b, hb⟩ := mem_iUnion.1 (hLO (hlineL i u hu))
      by_cases e : b = a
      · exact Or.inl (e ▸ hb)
      · exact Or.inr (mem_iUnion₂.2 ⟨b, e, hb⟩)
  choose c hc' using hcls
  have hgood : ∀ (s : Fin G.numLeaves → Fin na) (v : Space),
      (∀ i, (c i).2 = s (c i).1 → lineCoord i v ≠ 0) →
      ∀ l, J (Θ.map v) ∈ L → J (Θ.map v) ∉ O (l, s l) := fun s v hv l hL hOv => by
    obtain ⟨i, hi⟩ := (hpP₀ _).2 ((hJL _).1 hL)
    have h0 : lineCoord i v = 0 := by
      have hi' : Θ.plane ⟨v 0, v 1⟩ = Θ.plane ⟨(i : ℝ) + 1, 0⟩ :=
        (hfeet i).symm ▸ hi.symm
      have := (show Injective Θ.plane from Θ.plane.injective) hi'
      simp only [Complex.ext_iff] at this
      simp [lineCoord, Complex.ext_iff, this.1, this.2]
    have hc : c i = (l, s l) := by_contra fun hne =>
      disjoint_left.1 (hOd _ _ hne) (hc' i v h0) hOv
    exact hv i (by rw [hc]) h0
  refine ⟨m, c, fun s => q s ∘ J ∘ Θ.map, fun i => Θ.inv ∘ τ (e (ee i)),
    fun i => Θ.inv ∘ ν₀ (e (ee i)),
    Θ.inv ∘ f₀ ∘ Θ.map, Θ.inv '' S₀, X, fun s v hv => ?_, fun s v hv w hw h => ?_,
    fun i t w hw => ?_, hexch, hex.isCompact.image Θ.contDiff_inv.continuous, ?_,
    fun v hv => ?_, fun i => ?_, hcong⟩
  · obtain ⟨hqd, hqo⟩ := hq s _ (hgood s v hv)
    have hc' : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (J ∘ Θ.map) v :=
      (hJs.comp Θ.contDiff_map.contMDiff).contMDiffAt
    exact ⟨hqd.comp v hc', Manifold.Orientation.PreservesAt.comp hqo
      (Manifold.Orientation.PreservesAt.comp (hJo _) (Θ.preserves_map hΘh v)
        (hJs.mdifferentiableAt (by simp))
        (Θ.contDiff_map.contMDiff.mdifferentiableAt (n := ∞) (by simp)))
      (hqd.mdifferentiableAt (by simp)) (hc'.mdifferentiableAt (by simp))⟩
  · exact Θ.map_injective (hJi (hqi s (hgood s v hv) (hgood s w hw) h))
  · obtain ⟨-, hτ⟩ := htau (e (ee i)) t w hw.le
    have hkey : J (τ (e (ee i)) (t, w)) = κ' (ee i) (t, w) := by
      rw [hJS₀ _ (hex.tube_mem _ t w hw)]
      show Ψ.invFun 1 (S.chart x (τ (e (ee i)) (t, w))) = _
      rw [← hτ, Ψ.left_inv, he, ← htube _ t w hw.le, ends.apply_symm_apply]
    obtain ⟨hL, hκq⟩ := hqκ i t w hw.le
    refine ⟨fun h => hL ?_, ?_⟩
    · rw [← hkey, hJL, ← hpP₀]
      have h' := (mem_lineTubes_zero_iff Θ hfeet _).1 h
      simpa only [comp_apply, Θ.map_inv] using h'
    · intro s
      simp only [comp_apply, Θ.map_inv, hkey, hκq]
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨z, hz, hzu⟩ := Θ.covers _ (hS₀ hu).1.le
    simpa [ProductChart.inv, ← hzu] using hz
  · show Θ.inv (f₀ (Θ.map v)) = v
    rw [hex.apply_of_notMem _ fun h => hv ⟨_, h, Θ.inv_map v⟩, Θ.inv_map]
  · have h := congrArg (fun s => Θ.inv '' s) (hX.2 i)
    simp only [image_image, Θ.inv_map] at h
    simp only [image_image, comp_apply]
    exact h

end FiniteTypeFoundations.Slots

end
