import Canon.Lemmas.FundamentalGroup.Product
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.BandLevel
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Deletion
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Reduce
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Regions
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Surfaces of separating spheres carry no translations

Let loops act on the integers by a homomorphism. A labelling off a simply connected collared set
that separates extends over it: the labels on the two sides are shifted to match those of the
collar. So if all components of a labelled surface were separating spheres, some label would be
fixed by all loops.

## Main results

* `Canon.SpherePair.nonempty_labelling_union_of_separating`
-/

noncomputable section

open Set Topology Function Metric
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)

namespace Canon.SpherePair

variable {M : Type*} [TopologicalSpace M] {x₀ : M}
  {ψ : FundamentalGroup M x₀ →* Multiplicative ℤ}

/-- The action of the loops on the integers by a homomorphism. -/
def translate (ψ : FundamentalGroup M x₀ →* Multiplicative ℤ) (g : FundamentalGroup M x₀)
    (k : ℤ) : ℤ :=
  (ψ g).toAdd + k

/-- The labels shifted by a number. -/
def shift {W : Set M} (L : Labelling (translate ψ) W) (d : ℤ) : Labelling (translate ψ) W :=
  L.mapLabel (fun k => k + d) fun g k => by simp only [translate]; ring

/-- Two labellings of a path connected set differ by a number. -/
theorem exists_forall_eq_add [PathConnectedSpace M] {W : Set M}
    (L₁ L₂ : Labelling (translate ψ) W) (hW : IsPathConnected W) :
    ∃ d : ℤ, ∀ (x : M) (hx : x ∈ W) (p : Quotient x₀ x), L₁.toFun x hx p = L₂.toFun x hx p + d := by
  obtain ⟨a, ha, hjoin⟩ := hW
  set p₀ : Quotient x₀ a := .mk (PathConnectedSpace.somePath x₀ a)
  refine ⟨L₁.toFun a ha p₀ - L₂.toFun a ha p₀, fun x hx p => ?_⟩
  set η := (hjoin hx).somePath
  obtain ⟨g, rfl⟩ := exists_loop_trans_eq (p₀.trans (.mk η)) p
  simp only [L₁.map_loop, L₂.map_loop, L₁.map_path a x ha hx _ η (hjoin hx).somePath_mem,
    L₂.map_path a x ha hx _ η (hjoin hx).somePath_mem, translate]
  ring

/-- A simply connected set has a labelling. -/
theorem nonempty_labelling_of_simplyConnected [PathConnectedSpace M] {W : Set M}
    [SimplyConnectedSpace W] : Nonempty (Labelling (translate ψ) W) := by
  obtain ⟨⟨a, ha⟩⟩ : Nonempty W := PathConnectedSpace.nonempty
  set p₀ : Quotient x₀ a := .mk (PathConnectedSpace.somePath x₀ a)
  let L₀ : Labelling (translate ψ) ({a} : Set M) :=
    { toFun := fun x hx p => -(ψ (FundamentalGroup.fromPath
        ((p.cast rfl (show a = x from (mem_singleton_iff.1 hx).symm)).trans p₀.symm))).toAdd
      map_loop := fun x hx g p => by
        obtain rfl : x = a := mem_singleton_iff.1 hx
        simp only [translate, map_inv, toAdd_inv]
        rw [show FundamentalGroup.fromPath (((g.toPath.trans p).cast rfl rfl).trans p₀.symm) =
          FundamentalGroup.fromPath (g.toPath.trans ((p.cast rfl rfl).trans p₀.symm)) by
            simp [Path.Homotopic.Quotient.trans_assoc]]
        rw [show FundamentalGroup.fromPath (g.toPath.trans ((p.cast rfl rfl).trans p₀.symm)) =
          FundamentalGroup.fromPath ((p.cast rfl rfl).trans p₀.symm) * g from rfl, map_mul,
          toAdd_mul]
        ring
      map_path := fun x y hx hy p η hη => by
        obtain rfl : a = x := (mem_singleton_iff.1 hx).symm
        obtain rfl : a = y := (mem_singleton_iff.1 hy).symm
        rw [show η = Path.refl _ from Path.ext (funext fun t => mem_singleton_iff.1 (hη t)),
          Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl] }
  refine ⟨L₀.extend (W' := W) (fun x hx => ⟨a, rfl,
    (PathConnectedSpace.somePath (⟨x, hx⟩ : W) ⟨a, ha⟩).map continuous_subtype_val,
    fun t => Subtype.coe_prop _⟩) fun b c hb hc ζ hζ => ?_⟩
  obtain rfl : b = a := mem_singleton_iff.1 hb
  obtain rfl : c = b := mem_singleton_iff.1 hc
  refine ⟨Path.refl _, fun _ => rfl, ?_⟩
  let ζ' : Path (⟨c, ha⟩ : W) ⟨c, ha⟩ := ⟨⟨fun t => ⟨ζ t, hζ t⟩, by fun_prop⟩,
    Subtype.ext ζ.source, Subtype.ext ζ.target⟩
  have h := (SimplyConnectedSpace.paths_homotopic ζ' (Path.refl _)).map
    ⟨Subtype.val, continuous_subtype_val⟩
  exact h

/-- A labelling off the middle of a simply connected collar that separates extends over it. -/
theorem nonempty_labelling_union_of_separating [T2Space M] [ConnectedSpace M]
    [PathConnectedSpace M] {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [SimplyConnectedSpace Y] {c : Y × ℝ → M} (hc : IsOpenEmbedding c) {W : Set M} (hW : IsOpen W)
    (hWc : ∀ y t, c (y, t) ∈ W ↔ t ≠ 0) (hdis : W ⊆ (range fun y => c (y, 0))ᶜ)
    (hsep : ¬ IsPreconnected (range fun y => c (y, 0))ᶜ) (L : Labelling (translate ψ) W) :
    Nonempty (Labelling (translate ψ) (W ∪ range c)) := by
  set Q := range fun y => c (y, 0)
  have hQ : IsClosed Q :=
    (isCompact_range (hc.continuous.comp (Continuous.prodMk_left 0))).isClosed
  obtain ⟨A, B, hA, hB, hAne, hBne, hAB, hcov⟩ : ∃ A B : Set M, IsOpen A ∧ IsOpen B ∧
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Qᶜ := by
    unfold IsPreconnected at hsep
    push Not at hsep
    obtain ⟨u, v, hu, hv, hsub, hu', hv', hne⟩ := hsep
    refine ⟨Qᶜ ∩ u, Qᶜ ∩ v, hQ.isOpen_compl.inter hu, hQ.isOpen_compl.inter hv, hu', hv', ?_, ?_⟩
    · rw [disjoint_iff_inter_eq_empty, ← inter_inter_distrib_left, hne]
    · rw [← inter_union_distrib_left, inter_eq_left.2 hsub]
  have : PathConnectedSpace Y := inferInstance
  set pos := c '' (univ ×ˢ Ioi (0 : ℝ))
  set neg := c '' (univ ×ˢ Iio (0 : ℝ))
  have hpos : IsPathConnected pos := (isPathConnected_univ.prod
    ((convex_Ioi (0 : ℝ)).isPathConnected nonempty_Ioi)).image hc.continuous
  have hneg : IsPathConnected neg := (isPathConnected_univ.prod
    ((convex_Iio (0 : ℝ)).isPathConnected nonempty_Iio)).image hc.continuous
  have hoff : ∀ {s : Set (Y × ℝ)}, (∀ q ∈ s, q.2 ≠ 0) → c '' s ⊆ A ∪ B := by
    rintro s hs _ ⟨q, hq, rfl⟩
    rw [hcov]
    rintro ⟨y, hy⟩
    exact hs q hq (congrArg Prod.snd (hc.injective hy)).symm
  have hpAB : pos ⊆ A ∪ B := hoff fun q hq => (mem_Ioi.1 hq.2).ne'
  have hnAB : neg ⊆ A ∪ B := hoff fun q hq => (mem_Iio.1 hq.2).ne
  -- the two sides of the collar are on two sides of the sphere
  obtain ⟨A', B', hA', hB', hAB', hcov', hp, hn⟩ : ∃ A' B' : Set M, IsOpen A' ∧ IsOpen B' ∧
      Disjoint A' B' ∧ A' ∪ B' = Qᶜ ∧ pos ⊆ A' ∧ neg ⊆ B' := by
    have key : ∀ A B : Set M, IsOpen A → IsOpen B → B.Nonempty → A.Nonempty → Disjoint A B →
        A ∪ B = Qᶜ → pos ⊆ A → ¬ neg ⊆ A := by
      intro A B hA hB hBne hAne hAB hcov hp hn
      have hcB : Disjoint (range c) B := disjoint_left.2 fun x ⟨⟨y, t⟩, hx⟩ hxB => by
        subst hx
        rcases lt_trichotomy t 0 with ht | rfl | ht
        · exact disjoint_left.1 hAB (hn ⟨(y, t), ⟨trivial, ht⟩, rfl⟩) hxB
        · exact (hcov.le (.inr hxB)) ⟨y, rfl⟩
        · exact disjoint_left.1 hAB (hp ⟨(y, t), ⟨trivial, ht⟩, rfl⟩) hxB
      have huniv : (univ : Set M) ⊆ (A ∪ range c) ∪ B := fun x _ => by
        by_cases hx : x ∈ Q
        · obtain ⟨y, rfl⟩ := hx
          exact .inl (.inr (mem_range_self _))
        · rcases hcov.ge hx with h | h
          · exact .inl (.inl h)
          · exact .inr h
      obtain ⟨b, hb⟩ := hBne
      obtain ⟨x, hx, hx₁, hx₂⟩ := isPreconnected_univ (A ∪ range c) B
        (hA.union hc.isOpen_range) hB huniv (by simpa using hAne.mono subset_union_left)
        ⟨b, trivial, hb⟩
      rcases hx₁ with h | h
      · exact disjoint_left.1 hAB h hx₂
      · exact disjoint_left.1 hcB h hx₂
    rcases hpos.isConnected.isPreconnected.subset_or_subset hA hB hAB hpAB with h | h <;>
      rcases hneg.isConnected.isPreconnected.subset_or_subset hA hB hAB hnAB with h' | h'
    · exact absurd h' (key A B hA hB hBne hAne hAB hcov h)
    · exact ⟨A, B, hA, hB, hAB, hcov, h, h'⟩
    · exact ⟨B, A, hB, hA, hAB.symm, (union_comm B A).trans hcov, h, h'⟩
    · exact absurd h' (key B A hB hA hAne hBne hAB.symm ((union_comm B A).trans hcov) h)
  have : SimplyConnectedSpace (Y × ℝ) := SimplyConnectedSpace.prod
  have : SimplyConnectedSpace (range c) :=
    hc.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨Lc⟩ := nonempty_labelling_of_simplyConnected (ψ := ψ) (W := range c)
  have hpW : pos ⊆ W := image_subset_iff.2 fun q hq => (hWc q.1 q.2).2 (mem_Ioi.1 hq.2).ne'
  have hnW : neg ⊆ W := image_subset_iff.2 fun q hq => (hWc q.1 q.2).2 (mem_Iio.1 hq.2).ne
  obtain ⟨dp, hdp⟩ := exists_forall_eq_add (L.restrict hpW)
    (Lc.restrict (image_subset_range _ _)) hpos
  obtain ⟨dn, hdn⟩ := exists_forall_eq_add (L.restrict hnW)
    (Lc.restrict (image_subset_range _ _)) hneg
  let LA := shift (L.restrict (inter_subset_left : W ∩ A' ⊆ W)) (-dp)
  let LB := shift (L.restrict (inter_subset_left : W ∩ B' ⊆ W)) (-dn)
  let LW := LA.union LB (hW.inter hA') (hW.inter hB')
    fun x h₁ h₂ _ => (disjoint_left.1 hAB' h₁.2 h₂.2).elim
  refine ⟨(LW.union Lc ((hW.inter hA').union (hW.inter hB')) hc.isOpen_range ?_).restrict ?_⟩
  · rintro x hx₁ ⟨⟨y, t⟩, rfl⟩ p
    have ht : t ≠ 0 := (hWc y t).1 (hx₁.elim (·.1) (·.1))
    rcases lt_or_gt_of_ne ht with ht | ht
    · have hxn : c (y, t) ∈ neg := ⟨(y, t), ⟨trivial, ht⟩, rfl⟩
      have hxA : c (y, t) ∉ W ∩ A' := fun h => disjoint_left.1 hAB' h.2 (hn hxn)
      rw [show LW.toFun _ hx₁ p = LB.toFun _ (hx₁.resolve_left hxA) p from dif_neg hxA]
      have := hdn _ hxn p
      show L.toFun _ _ p + -dn = Lc.toFun _ _ p
      rw [show L.toFun _ _ p = Lc.toFun _ _ p + dn from this]
      ring
    · have hxp : c (y, t) ∈ pos := ⟨(y, t), ⟨trivial, ht⟩, rfl⟩
      have hxA : c (y, t) ∈ W ∩ A' := ⟨(hWc y t).2 ht.ne', hp hxp⟩
      rw [show LW.toFun _ hx₁ p = LA.toFun _ hxA p from dif_pos hxA]
      show L.toFun _ _ p + -dp = Lc.toFun _ _ p
      rw [show L.toFun _ _ p = Lc.toFun _ _ p + dp from hdp _ hxp p]
      ring
  · rintro x (hx | hx)
    · exact .inl ((hcov'.ge (hdis hx)).imp (⟨hx, ·⟩) (⟨hx, ·⟩))
    · exact .inr hx

end Canon.SpherePair

end
