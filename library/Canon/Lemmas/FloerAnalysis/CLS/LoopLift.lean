/-
Lifting paths in a symmetric product of a surface to paths of tuples of points.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.SymmetricProduct.Topology
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Homotopy.Product
import Mathlib.Topology.Subpath

/-!
# Paths in a symmetric product lift to paths of tuples

A point of a manifold has a neighbourhood in which paths with the same ends are homotopic in
the manifold.  So, as the quotient map from the `d`-fold product of a surface to its symmetric
product is open, every path in the symmetric product is homotopic relative to its ends to the
image of a path of tuples that starts at any tuple over its start.  For loops at a tuple with
all entries equal the lifted path is a tuple of loops; hence the loops of the symmetric product
all come from loops of one entry, and they commute as soon as there are two entries.

## Main results

* `FloerAnalysis.LoopLift.exists_lift`: lifting of paths up to homotopy.
* `FloerAnalysis.LoopLift.surjective_entryHom`: the loops of one entry give all loops.
* `FloerAnalysis.LoopLift.mul_comm_fundamentalGroup`: for `d ≥ 2` the fundamental group of the
  symmetric product of a surface is commutative.
-/

noncomputable section

namespace FloerAnalysis

namespace LoopLift

open Set Filter Topology SymmetricProductSpace
open scoped unitInterval

section Charted

variable {X : Type*} [TopologicalSpace X]

/-- Every point of a space modelled on a normed space has an open neighbourhood in which any
two paths with the same ends are homotopic in the space. -/
theorem exists_isOpen_homotopic (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] (x : X) : ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
    ∀ (a b : X) (γ γ' : Path a b), range γ ⊆ W → range γ' ⊆ W → γ.Homotopic γ' := by
  set c := chartAt E x with hc
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.1 c.open_target (c x) (c.map_source (mem_chart_source E x))
  refine ⟨c.source ∩ c ⁻¹' Metric.ball (c x) r,
    c.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨mem_chart_source E x, Metric.mem_ball_self hr⟩, fun a b γ γ' hγ hγ' => ?_⟩
  set L : I × I → E := fun p => (1 - (p.1 : ℝ)) • c (γ p.2) + (p.1 : ℝ) • c (γ' p.2) with hL
  have hs : ∀ t, γ t ∈ c.source ∧ γ' t ∈ c.source := fun t =>
    ⟨(hγ ⟨t, rfl⟩).1, (hγ' ⟨t, rfl⟩).1⟩
  have hLmem : ∀ p, L p ∈ c.target := fun p =>
    hball ((convex_ball (c x) r) (hγ ⟨p.2, rfl⟩).2 (hγ' ⟨p.2, rfl⟩).2 (sub_nonneg.2 p.1.2.2)
      p.1.2.1 (sub_add_cancel _ _))
  have hcγ : Continuous fun t => c (γ t) :=
    c.continuousOn.comp_continuous γ.continuous fun t => (hs t).1
  have hcγ' : Continuous fun t => c (γ' t) :=
    c.continuousOn.comp_continuous γ'.continuous fun t => (hs t).2
  have hLc : Continuous L :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hcγ.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul (hcγ'.comp continuous_snd))
  refine ⟨{
    toFun := fun p => c.symm (L p)
    continuous_toFun := c.continuousOn_symm.comp_continuous hLc hLmem
    map_zero_left := fun t => by simp [hL, c.left_inv (hs t).1]
    map_one_left := fun t => by simp [hL, c.left_inv (hs t).2]
    prop' := fun s t ht => by
      rcases ht with rfl | rfl <;>
        simp [hL, ← add_smul, c.left_inv (show a ∈ c.source from γ.source ▸ (hs 0).1),
          c.left_inv (show b ∈ c.source from γ.target ▸ (hs 1).1)] }⟩

end Charted

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The path `γ` of the symmetric product is homotopic to the image of a path of tuples that
starts at `p₀`. -/
def HasLift (p₀ : Fin d → S) {x y : SymmetricProductSpace S d} (γ : Path x y) : Prop :=
  ∃ (p₁ : Fin d → S) (L : Path p₀ p₁) (e₀ : x = mk p₀) (e₁ : y = mk p₁),
    γ.Homotopic ((L.map (mk (S := S) (d := d)).continuous).cast e₀ e₁)

/-- Lifting does not depend on the representative of a homotopy class. -/
theorem HasLift.congr {p₀ : Fin d → S} {x y : SymmetricProductSpace S d} {γ γ' : Path x y}
    (h : HasLift p₀ γ) (hγ : γ'.Homotopic γ) : HasLift p₀ γ' :=
  let ⟨p₁, L, e₀, e₁, hL⟩ := h
  ⟨p₁, L, e₀, e₁, hγ.trans hL⟩

/-- Lifts of consecutive paths concatenate. -/
theorem HasLift.trans {p₀ : Fin d → S} {x y z : SymmetricProductSpace S d} {γ : Path x y}
    {γ' : Path y z} (h : HasLift p₀ γ) (h' : ∀ p, SymmetricProductSpace.mk p = y → HasLift p γ') :
    HasLift p₀ (γ.trans γ') := by
  obtain ⟨p₁, L, rfl, rfl, hL⟩ := h
  obtain ⟨p₂, L', e₀, rfl, hL'⟩ := h' p₁ rfl
  refine ⟨p₂, L.trans L', rfl, rfl, ?_⟩
  rw [Path.cast_rfl_rfl] at hL hL' ⊢
  rw [Path.map_trans]
  exact hL.hcomp hL'

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- Every point of the symmetric product has a neighbourhood whose paths lift. -/
theorem exists_nhds_hasLift (s : SymmetricProductSpace S d) :
    ∃ U : Set (SymmetricProductSpace S d), IsOpen U ∧ s ∈ U ∧
      ∀ (x y : SymmetricProductSpace S d) (γ : Path x y), range γ ⊆ U →
        ∀ p, (mk (S := S) (d := d)) p = x → HasLift p γ := by
  obtain ⟨W, hW, hsW, hWh⟩ := exists_isOpen_homotopic (Fin d → ℂ) s
  obtain ⟨p₀, rfl⟩ := mk_surjective s
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have hpre : (mk (S := S) (d := d)) ⁻¹' W ∈ 𝓝 p₀ :=
    (mk (S := S) (d := d)).continuous.continuousAt.preimage_mem_nhds (hW.mem_nhds hsW)
  rw [nhds_pi, Filter.mem_pi] at hpre
  obtain ⟨T, -, B, hB, hBW⟩ := hpre
  have hV : ∀ k, ∃ V : Set S, IsOpen V ∧ p₀ k ∈ V ∧ V ⊆ B k ∧ IsPathConnected V := by
    intro k
    obtain ⟨V, hVB, hVo, hV⟩ := mem_nhds_iff.1 (hB k)
    exact ⟨pathComponentIn V (p₀ k), hVo.pathComponentIn (p₀ k), mem_pathComponentIn_self hV,
      pathComponentIn_subset.trans hVB, isPathConnected_pathComponentIn hV⟩
  choose V hVo hVp hVB hVc using hV
  refine ⟨W ∩ mk '' pi univ V,
    hW.inter (isOpenMap_mk _ (isOpen_set_pi finite_univ fun k _ => hVo k)),
    ⟨hsW, p₀, fun k _ => hVp k, rfl⟩, fun x y γ hγ p hp => ?_⟩
  obtain ⟨bx, hbx, hbx'⟩ := (hγ ⟨0, γ.source⟩).2
  obtain ⟨b, hb, hb'⟩ := (hγ ⟨1, γ.target⟩).2
  obtain ⟨τ, rfl⟩ := (mk_eq_mk_iff bx p).1 (hbx'.trans hp.symm)
  choose P hP using fun k => (hVc (τ k)).joinedIn (bx (τ k)) (hbx (τ k) trivial) (b (τ k))
    (hb (τ k) trivial)
  refine ⟨b ∘ τ, Path.pi P, hp.symm, ?_, hWh _ _ _ _ (fun z hz => (hγ hz).1) ?_⟩
  · rw [← hb']
    exact (mk_eq_mk_iff b (b ∘ τ)).2 ⟨τ, rfl⟩
  · rintro _ ⟨t, rfl⟩
    rw [Path.cast_coe, Path.map_coe, Function.comp_apply]
    have : mk (fun k => P k t) = mk (fun k => P (τ.symm k) t) :=
      (mk_eq_mk_iff _ _).2 ⟨τ.symm, rfl⟩
    refine (show (mk (S := S) (d := d)) (fun k => P k t) ∈ W from ?_)
    rw [this]
    refine hBW fun k _ => hVB k ?_
    simpa using hP (τ.symm k) t

/-- Every path in the symmetric product of a surface is homotopic relative to its ends to the
image of a path of tuples that starts at a given tuple over its start. -/
theorem exists_lift {x y : SymmetricProductSpace S d} (γ : Path x y) (p₀ : Fin d → S)
    (hp : (mk (S := S) (d := d)) p₀ = x) : HasLift p₀ γ := by
  choose U hUo hUm hU using fun s : SymmetricProductSpace S d => exists_nhds_hasLift s
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun s => γ ⁻¹' U s)
      (fun s => (hUo s).preimage γ.continuous) fun r _ => mem_iUnion.2 ⟨γ r, hUm _⟩
  have key : ∀ m, HasLift p₀ (γ.subpath 0 (t m)) := by
    intro m
    induction m with
    | zero =>
      rw [ht0]
      refine ⟨p₀, Path.refl p₀, γ.source.trans hp.symm, γ.source.trans hp.symm, ?_⟩
      rw [Path.subpath_self]
      convert Path.Homotopic.refl _ using 1
      ext r
      simp [γ.source, hp]
    | succ m ih =>
      obtain ⟨s, hs⟩ := hsub m
      refine HasLift.congr (ih.trans fun p hp' => hU s _ _ (γ.subpath (t m) (t (m + 1))) ?_ p hp')
        (Path.Homotopic.symm ⟨Path.Homotopy.subpathTransSubpath γ 0 (t m) (t (m + 1))⟩)
      rw [Path.range_subpath_of_le γ _ _ (htm (Nat.le_succ m))]
      exact image_subset_iff.2 hs
  have h1 := key n
  rw [hn n le_rfl, Path.subpath_zero_one] at h1
  obtain ⟨p₁, L, e₀, e₁, hL⟩ := h1
  refine ⟨p₁, L, γ.source.symm.trans e₀, γ.target.symm.trans e₁, ?_⟩
  obtain ⟨H⟩ := hL
  exact ⟨H.cast (Path.ext rfl) (Path.ext rfl)⟩

section FundamentalGroup

variable (o : S)

/-- The tuple of `d` points that are all `o`. -/
def diag (d : ℕ) (o : S) : Fin d → S := fun _ => o

/-- The loops of tuples at the tuple of equal entries give loops of the symmetric product. -/
def tupleHom (d : ℕ) (o : S) :
    (Fin d → FundamentalGroup S o) →*
      FundamentalGroup (SymmetricProductSpace S d) ((mk (S := S) (d := d)) (diag d o)) where
  toFun g := FundamentalGroup.fromPath
    ((Path.Homotopic.pi fun k => FundamentalGroup.toPath (g k)).map (mk (S := S) (d := d)))
  map_one' := by
    have : (Path.Homotopic.pi fun _ : Fin d => Path.Homotopic.Quotient.refl o) =
        Path.Homotopic.Quotient.refl (diag d o) := Path.Homotopic.pi_lift fun _ => Path.refl o
    change (Path.Homotopic.pi fun _ : Fin d => Path.Homotopic.Quotient.refl o).map
      (mk (S := S) (d := d)) = _
    rw [this]
    rfl
  map_mul' g h := by
    change (Path.Homotopic.pi fun k =>
        (FundamentalGroup.toPath (h k)).trans (FundamentalGroup.toPath (g k))).map
          (mk (S := S) (d := d)) =
      ((Path.Homotopic.pi fun k => FundamentalGroup.toPath (h k)).map (mk (S := S) (d := d))).trans
        ((Path.Homotopic.pi fun k => FundamentalGroup.toPath (g k)).map (mk (S := S) (d := d)))
    rw [← Path.Homotopic.comp_pi_eq_pi_comp]
    induction (Path.Homotopic.pi fun k => FundamentalGroup.toPath (g k)) using
      Path.Homotopic.Quotient.ind with | mk a =>
    induction (Path.Homotopic.pi fun k => FundamentalGroup.toPath (h k)) using
      Path.Homotopic.Quotient.ind with | mk b =>
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map, Path.map_trans]
    rfl

/-- The loops of tuples give all loops of the symmetric product. -/
theorem surjective_tupleHom (d : ℕ) : Function.Surjective (tupleHom d o) := by
  intro G
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective G
  obtain ⟨p₁, L, e₀, e₁, hL⟩ := exists_lift γ (diag d o) rfl
  obtain ⟨τ, hτ⟩ := (mk_eq_mk_iff (diag d o) p₁).1 e₁
  obtain rfl : p₁ = diag d o := hτ
  refine ⟨fun k => FundamentalGroup.fromPath (Path.Homotopic.proj k (.mk L)), ?_⟩
  change (Path.Homotopic.pi fun k => Path.Homotopic.proj k (Path.Homotopic.Quotient.mk L)).map
    (mk (S := S) (d := d)) = Path.Homotopic.Quotient.mk γ
  rw [Path.Homotopic.pi_proj, Path.Homotopic.Quotient.eq.2 hL, ← Path.Homotopic.Quotient.mk_map]
  rfl

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Permuting the entries does not change the loop of the symmetric product. -/
theorem tupleHom_comp_perm (g : Fin d → FundamentalGroup S o) (τ : Equiv.Perm (Fin d)) :
    tupleHom d o (g ∘ τ) = tupleHom d o g := by
  choose L hL using fun k => Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath (g k))
  change (Path.Homotopic.pi fun k => FundamentalGroup.toPath (g (τ k))).map
      (mk (S := S) (d := d)) =
    (Path.Homotopic.pi fun k => FundamentalGroup.toPath (g k)).map (mk (S := S) (d := d))
  simp only [← hL]
  rw [Path.Homotopic.pi_lift fun k => L (τ k), Path.Homotopic.pi_lift L,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map]
  congr 1
  ext t
  exact ((mk_eq_mk_iff (fun k => L k t) fun k => L (τ k) t).2 ⟨τ, rfl⟩).symm

/-- The loop of the symmetric product of a loop of one entry, the others staying fixed. -/
def entryHom [NeZero d] :
    FundamentalGroup S o →*
      FundamentalGroup (SymmetricProductSpace S d) ((mk (S := S) (d := d)) (diag d o)) :=
  (tupleHom d o).comp (MonoidHom.mulSingle (fun _ : Fin d => FundamentalGroup S o) 0)

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A loop of any one entry gives the same loop of the symmetric product. -/
theorem tupleHom_mulSingle [NeZero d] (i : Fin d) (a : FundamentalGroup S o) :
    tupleHom d o (Pi.mulSingle i a) = entryHom (d := d) o a := by
  rw [← tupleHom_comp_perm o (Pi.mulSingle i a) (Equiv.swap 0 i)]
  refine congrArg (tupleHom d o) (funext fun k => ?_)
  simp only [Function.comp_apply, MonoidHom.mulSingle_apply]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rcases eq_or_ne k i with rfl | hki
    · simp [Ne.symm hk]
    · simp [Equiv.swap_apply_of_ne_of_ne hk hki, hk, hki]

/-- The loops of one entry give every loop of the symmetric product. -/
theorem surjective_entryHom [NeZero d] : Function.Surjective (entryHom (d := d) o) := by
  intro G
  obtain ⟨g, rfl⟩ := surjective_tupleHom o d G
  exact Subgroup.pi_mem_of_mulSingle_mem
    (H := (entryHom (d := d) o).range.comap (tupleHom d o)) g
    fun i => ⟨g i, (tupleHom_mulSingle o i (g i)).symm⟩

/-- The fundamental group of the symmetric product of a surface with two or more entries is
commutative. -/
theorem mul_comm_fundamentalGroup (hd : 2 ≤ d)
    (G H : FundamentalGroup (SymmetricProductSpace S d) ((mk (S := S) (d := d)) (diag d o))) :
    G * H = H * G := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨a, rfl⟩ := surjective_entryHom o G
  obtain ⟨b, rfl⟩ := surjective_entryHom o H
  have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, hd⟩ := by simp
  rw [← tupleHom_mulSingle o ⟨0, by omega⟩ a, ← tupleHom_mulSingle o ⟨1, hd⟩ b, ← map_mul,
    ← map_mul]
  exact congrArg (tupleHom d o)
    (Pi.mulSingle_commute (f := fun _ : Fin d => FundamentalGroup S o) hne a b).eq

end FundamentalGroup

end LoopLift

end FloerAnalysis
