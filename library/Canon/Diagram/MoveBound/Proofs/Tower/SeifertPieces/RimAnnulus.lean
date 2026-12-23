/-
An injective surface in a level with a rim of fibre class.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Level
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Bottom
import Canon.Lemmas.Surface.PointPush.PantsGroup
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Surface.AnnulusRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Examples
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Pairs
import Canon.Other.Proofs.Lemmas.Topology.CircleInjective

/-!
# The annulus of a rim of fibre class

A two-sided injective surface in a piece of space with one rim of fibre class and at most one
other rim is one annulus between them: the group of the component at the rim is free with a
non-trivial centre, so it is commutative.

## Main results

* `LowDimensionalTopology.Tower.exists_rim_annulus`: the annulus, starting at the rim as parametrised.

This file contains auxiliary lemmas only.
-/

open Set Function Topology Real
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath toPath)
open Canon (manifoldBoundary IsOrientableManifold)
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology.Tower

variable {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}

/-- The fibre class commutes with every class. -/
theorem IsFibreClass.commute (hh : IsFibreClass X h) (x : X) (a : FundamentalGroup X x) :
    a * h x = h x * a := by
  obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (toPath a)
  have hn := hh.natural x x l
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, hl, MulAut.conj_apply] at hn
  exact mul_inv_eq_iff_eq_mul.1 hn

/-- An injective map of the circle into a set homeomorphic to the circle covers it. -/
theorem range_eq_of_subset_range {T : Type*} [TopologicalSpace T] [T2Space T] {γ δ : Circle → T}
    (hγ : Continuous γ) (hγi : Injective γ) (hδ : Continuous δ) (hδi : Injective δ)
    (hsub : range γ ⊆ range δ) : range γ = range δ := by
  let η := (hδ.isClosedEmbedding hδi).isEmbedding.toHomeomorph
  let f : Circle → Circle := fun z => η.symm ⟨γ z, hsub (mem_range_self z)⟩
  have hf : Continuous f := η.symm.continuous.comp (hγ.subtype_mk _)
  have hval : ∀ z, δ (f z) = γ z := fun z => congrArg Subtype.val (η.apply_symm_apply _)
  refine subset_antisymm hsub ?_
  rintro _ ⟨u, rfl⟩
  obtain ⟨z, rfl⟩ := Canon.surjective_of_injective_circle hf
    (fun a b hab => hγi (by rw [← hval a, ← hval b, hab])) u
  exact ⟨z, (hval z).symm⟩

/-- A free group with a central element other than one is commutative. -/
theorem commute_of_central_freeGroup {ι G : Type*} [Group G] (d : G ≃* FreeGroup ι) {c : G}
    (hc : c ≠ 1) (hcen : ∀ a, a * c = c * a) (a b : G) : a * b = b * a := by
  rcases subsingleton_or_nontrivial ι with hι | hι
  · refine d.injective ?_
    rw [map_mul, map_mul]
    have hof : ∀ x y, x ∈ range (FreeGroup.of : ι → FreeGroup ι) →
        y ∈ range (FreeGroup.of : ι → FreeGroup ι) → Commute x y := by
      rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
      rw [Subsingleton.elim i j]
    exact Subgroup.closure_induction₂ (p := fun x y _ _ => Commute x y) hof
      (fun x _ => Commute.one_left x) (fun x _ => Commute.one_right x)
      (fun _ _ _ _ _ _ h₁ h₂ => h₁.mul_left h₂) (fun _ _ _ _ _ _ h₁ h₂ => h₁.mul_right h₂)
      (fun _ _ _ _ h => h.inv_left) (fun _ _ _ _ h => h.inv_right)
      (FreeGroup.closure_range_of ι ▸ Subgroup.mem_top (d a))
      (FreeGroup.closure_range_of ι ▸ Subgroup.mem_top (d b))
  · classical
    refine absurd (d.injective (a₁ := c) (a₂ := 1) ?_) hc
    have hm : d c ∈ Subgroup.center (FreeGroup ι) := Subgroup.mem_center_iff.2 fun x => by
      obtain ⟨y, rfl⟩ := d.surjective x
      rw [← map_mul, ← map_mul, hcen]
    rw [FreeGroup.center_eq_bot, Subgroup.mem_bot] at hm
    rw [hm, map_one]

/-- An injective circle in the ends of an annulus is the start of another parametrisation. -/
theorem exists_annulus_start {F : Type*} [TopologicalSpace F] (e : Circle × I ≃ₜ F)
    {δ : Circle → F} (hδ : Continuous δ) (hδi : Injective δ)
    (hends : ∀ z, (e.symm (δ z)).2 = 0 ∨ (e.symm (δ z)).2 = 1) :
    ∃ e' : Circle × I ≃ₜ F, (∀ z, e' (z, 0) = δ z) ∧
      ∀ x, ((e'.symm x).2 = 0 ∨ (e'.symm x).2 = 1) ↔ ((e.symm x).2 = 0 ∨ (e.symm x).2 = 1) := by
  let f : Circle → ℝ := fun z => ((e.symm (δ z)).2 : ℝ)
  have hf : Continuous f := by fun_prop
  have hfv : ∀ z, f z = 0 ∨ f z = 1 := fun z => (hends z).imp (fun h => by simp [f, h])
    fun h => by simp [f, h]
  have hconst : ∀ z, f z = f 1 := fun z => by
    by_contra hz
    have hhalf : (1 / 2 : ℝ) ∈ range f := (isPreconnected_range hf).ordConnected.uIcc_subset
      (mem_range_self z) (mem_range_self 1) (by
        rcases hfv z with h | h <;> rcases hfv 1 with h' | h' <;> rw [h, h'] at hz ⊢ <;>
          first | exact absurd rfl hz | norm_num [mem_uIcc])
    obtain ⟨w, hw⟩ := hhalf
    rcases hfv w with h | h <;> rw [h] at hw <;> norm_num at hw
  obtain ⟨e₂, he₂, hstart⟩ : ∃ e₂ : Circle × I ≃ₜ F,
      (∀ x, ((e₂.symm x).2 = 0 ∨ (e₂.symm x).2 = 1) ↔ ((e.symm x).2 = 0 ∨ (e.symm x).2 = 1)) ∧
      ∀ z, (e₂.symm (δ z)).2 = 0 := by
    rcases hfv 1 with h1 | h1
    · exact ⟨e, fun _ => Iff.rfl, fun z => Subtype.ext ((hconst z).trans h1)⟩
    · refine ⟨((Homeomorph.refl Circle).prodCongr unitInterval.symmHomeomorph).trans e,
        fun x => ?_, fun z => ?_⟩
      · show (unitInterval.symm (e.symm x).2 = 0 ∨ unitInterval.symm (e.symm x).2 = 1) ↔ _
        rw [unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm]
      · exact unitInterval.symm_eq_zero.2 (Subtype.ext ((hconst z).trans h1))
  let φ : Circle → Circle := fun z => (e₂.symm (δ z)).1
  have hφ : ∀ z, e₂ (φ z, 0) = δ z := fun z => by
    rw [← hstart z]
    exact e₂.apply_symm_apply _
  have hφi : Injective φ := fun z w hzw => hδi (by rw [← hφ z, ← hφ w, hzw])
  have hφc : Continuous φ := by fun_prop
  let Φ : Circle ≃ₜ Circle := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective φ ⟨hφi, Canon.surjective_of_injective_circle hφc hφi⟩) hφc
  exact ⟨(Φ.prodCongr (Homeomorph.refl I)).trans e₂, hφ, fun x => he₂ x⟩

/-- **The annulus of a rim of fibre class.**  A two-sided injective compact surface in a piece of
space, with every component meeting the frontier and the frontier met in two circles, one of them
of fibre class, is an annulus from the one to the other. -/
theorem exists_rim_annulus (hh : IsFibreClass X h) (hX : TopManifold.IsTopologicalManifold 3 X)
    (hne : (interior X).Nonempty) {S : Set X} (hSc : IsCompact S)
    (hS : TopManifold.IsTopologicalManifold 2 S) {c : S × ℝ → X} (hc : IsOpenEmbedding c)
    (hc0 : ∀ x : S, c (x, 0) = x)
    (hinj : ∀ x : S,
      Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) x))
    (hedge : ∀ x : S, ∃ w ∈ connectedComponent x, (w : EuclideanSpace ℝ (Fin 3)) ∈ frontier X)
    {γ γ' : Circle → X} (hγ : Continuous γ) (hγi : Injective γ) (hγ' : Continuous γ')
    (hγi' : Injective γ')
    (hrims : ∀ x : X, x ∈ S ∧ (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier X ↔
      x ∈ range γ ∪ range γ')
    (hclass : ∃ l : Path (γ 1) (γ 1), (∀ s : I, l s = γ (Circle.exp (2 * π * (s : ℝ)))) ∧
      fromPath (qmk l) = h (γ 1)) :
    ∃ e : Circle × I ≃ₜ S, (∀ z, (e (z, 0) : X) = γ z) ∧
      range (fun z => (e (z, 1) : X)) = range γ' := by
  have hγS : ∀ z, γ z ∈ S := fun z => ((hrims _).2 (.inl (mem_range_self z))).1
  let x₀ : S := ⟨γ 1, hγS 1⟩
  let δ : C(Circle, S) := ⟨fun z => ⟨γ z, hγS z⟩, hγ.subtype_mk _⟩
  have hXor : IsOrientableManifold 3 X := isOrientableManifold_of_space hX hne
  have hS' := hS.toOther
  have : Nonempty (S × ℝ) := ⟨(x₀, 0)⟩
  have hSor : IsOrientableManifold 2 S :=
    Canon.isOrientableManifold_two_of_prod_real hS' (hXor.of_isOpenEmbedding hc)
  -- the boundary of the surface is the frontier met by it
  have hbd : ∀ x : S,
      x ∈ manifoldBoundary 2 S ↔ (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier X := fun x => by
    rw [← hS'.mem_manifoldBoundary_prod_real_iff (p := (x, 0)),
      ← Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding hc, hc0, ← hX.boundary_eq_other,
      boundary_eq_preimage_frontier hX]
    rfl
  -- the component at the rim
  have : LocallyPathConnectedSpace S := hS'.locallyPathConnectedSpace
  set F : Set S := connectedComponent x₀
  have hF : IsClopen F := isClopen_connectedComponent
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF.isClosed.isCompact
  have : ConnectedSpace F := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : Nonempty F := ⟨⟨x₀, mem_connectedComponent⟩⟩
  have hFor : IsOrientableManifold 2 F :=
    hSor.of_isOpenEmbedding hF.isOpen.isOpenEmbedding_subtypeVal
  have hFbd : ∀ x : F, x ∈ manifoldBoundary 2 F ↔ (x.1 : EuclideanSpace ℝ (Fin 3)) ∈ frontier X :=
    fun x => by
      rw [← Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding hF.isOpen.isOpenEmbedding_subtypeVal]
      exact hbd _
  have hδF : ∀ z, δ z ∈ F := fun z => (isPreconnected_range δ.continuous).subset_connectedComponent
    (show x₀ ∈ range δ from ⟨1, rfl⟩) (mem_range_self z)
  let δF : C(Circle, F) := ⟨fun z => ⟨δ z, hδF z⟩, δ.continuous.subtype_mk _⟩
  have hδfr : ∀ z, δF z ∈ manifoldBoundary 2 F := fun z =>
    (hFbd _).2 ((hrims _).2 (.inl (mem_range_self z))).2
  -- its group is commutative
  obtain ⟨l, hl, hlh⟩ := hclass
  let incF : C(F, S) := ⟨Subtype.val, continuous_subtype_val⟩
  let incS : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hmap : Injective (FundamentalGroup.map (incS.comp incF) (δF 1)) := fun a b hab => by
    rw [Canon.fundamentalGroup_map_comp_apply, Canon.fundamentalGroup_map_comp_apply] at hab
    exact (Canon.bijective_map_val_of_connectedComponent_subset (L := F) (x := x₀)
      mem_connectedComponent subset_rfl).1 (hinj _ hab)
  let lF : Path (δF 1) (δF 1) :=
    { toFun := fun s => δF (Circle.exp (2 * π * (s : ℝ)))
      source' := by simp
      target' := by simp }
  let a₀ : FundamentalGroup F (δF 1) := fromPath (qmk lF)
  have ha₀ : FundamentalGroup.map (incS.comp incF) (δF 1) a₀ = h (γ 1) := by
    rw [← hlh]
    refine congrArg fromPath (congrArg qmk (Path.ext (funext fun s => ?_)))
    exact (hl s).symm
  have hne1 : a₀ ≠ 1 := fun e => hh.infinite (γ 1) (by
    rw [← ha₀, e, map_one]
    exact IsOfFinOrder.one)
  have hcen : ∀ a, a * a₀ = a₀ * a := fun a => hmap (by
    rw [map_mul, map_mul, ha₀]
    exact hh.commute _ _)
  obtain ⟨g, b, hT, -, hfree⟩ := hFor.exists_isSurfaceOfType (δF 1)
  have hb0 : 0 < b := by
    obtain ⟨q⟩ := hT.boundaryComponents
    exact Fin.pos (q (ConnectedComponents.mk ⟨δF 1, hδfr 1⟩))
  obtain ⟨d⟩ := hfree hb0
  have : Nontrivial (FundamentalGroup F (δF 1)) := ⟨a₀, 1, hne1⟩
  obtain ⟨e₁⟩ := hFor.nonempty_homeomorph_annulus_of_commute ⟨δF 1, hδfr 1⟩
    (commute_of_central_freeGroup d hne1 hcen)
  have he₁ : ∀ x : F, x.1.1.1 ∈ frontier X ↔ ((e₁.symm x).2 = 0 ∨ (e₁.symm x).2 = 1) := fun x => by
    rw [← hFbd, ← Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding e₁.symm.isOpenEmbedding,
      Canon.Annulus.mem_boundary_iff]
    simp only [Icc.coe_eq_zero, Icc.coe_eq_one]
  obtain ⟨e₃, he₃', hends₃⟩ := exists_annulus_start e₁ δF.continuous
    (fun z w hzw => hγi (congrArg (fun u : F => u.1.1) hzw))
    fun z => (he₁ _).1 ((hrims _).2 (.inl (mem_range_self z))).2
  have he₃ : ∀ z, (e₃ (z, 0)).1.1 = γ z := fun z => congrArg (fun u : F => u.1.1) (he₃' z)
  have hfr₃ : ∀ z, (e₃ (z, 1)).1.1.1 ∈ frontier X := fun z =>
    (he₁ _).2 ((hends₃ _).1 (.inr (by rw [e₃.symm_apply_apply])))
  -- the other end is the other rim
  let γ₁ : Circle → X := fun z => (e₃ (z, 1)).1.1
  have hγ₁i : Injective γ₁ := fun z w hzw =>
    (congrArg Prod.fst (e₃.injective (Subtype.ext (Subtype.ext hzw))) : _)
  have hγ₁ : range γ₁ ⊆ range γ' := by
    rintro _ ⟨z, rfl⟩
    rcases (hrims _).1 ⟨(e₃ (z, 1)).1.2, hfr₃ z⟩ with ⟨w, hw⟩ | hw
    · have := e₃.injective (Subtype.ext (Subtype.ext ((he₃ w).trans hw)) :
        e₃ (w, 0) = e₃ (z, 1))
      simp at this
    · exact hw
  have hrange := range_eq_of_subset_range (by fun_prop) hγ₁i hγ' hγi' hγ₁
  -- the component is all
  have hall : ∀ x : S, x ∈ F := fun x => by
    obtain ⟨w, hwx, hw⟩ := hedge x
    have hwF : w ∈ F := by
      rcases (hrims _).1 ⟨w.2, hw⟩ with ⟨z, hz⟩ | hz
      · exact (Subtype.ext hz : δ z = w) ▸ hδF z
      · rw [← hrange] at hz
        obtain ⟨z, hz⟩ := hz
        exact (Subtype.ext hz : (e₃ (z, 1)).1 = w) ▸ (e₃ (z, 1)).2
    show x ∈ connectedComponent x₀
    rw [connectedComponent_eq hwF, ← connectedComponent_eq hwx]
    exact mem_connectedComponent
  let ψ : F ≃ₜ S :=
    (Homeomorph.setCongr (eq_univ_of_forall hall)).trans (Homeomorph.Set.univ S)
  exact ⟨e₃.trans ψ, he₃, hrange⟩

end LowDimensionalTopology.Tower
