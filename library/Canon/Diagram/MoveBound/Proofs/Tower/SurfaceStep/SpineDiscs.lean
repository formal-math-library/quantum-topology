/-
The cut of a surface along the arcs of the letters of its spine.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.CutDiscs
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.CutMatch
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Pullback
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Spine

/-!
# The discs of a spine

A surface collapsed to its spine and refined to one letter on each edge, with midpoints for the
letters, is lettered, its classes being those of the anchors.  Cut along the arcs it has as Euler
characteristic at least the number of the old vertices, and each component holds one of them.  So
the components are discs with one old vertex each, whose class is that of the ends of the disc.

## Main results

* `LowDimensionalTopology.Tower.isLetteredSurface_spine`: **the discs of a spine**.
-/

open Finset Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {α : Type*} [DecidableEq α]

/-- An edge between unmarked points joins their copies in a component. -/
theorem mem_component_of_edge {κ : Type*} [DecidableEq κ] {S : Finset (Finset α)} {W : Finset α}
    {ψ : α → α → FreeGroup κ} (hcut : IsSurface (cutSurface S W ψ))
    {u : Finset (α × Option Bool)} {p q : α} (he : ({p, q} : Finset α) ∈ edges S) (hp : p ∉ W)
    (hq : q ∉ W) (h : (p, (none : Option Bool)) ∈ vertices (component (cutSurface S W ψ) u)) :
    (q, (none : Option Bool)) ∈ vertices (component (cutSurface S W ψ) u) := by
  obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 he
  have hl : ∀ x ∈ ({p, q} : Finset α), x ∉ W → cutLift S W ψ t x = (x, none) := fun x _ hx => by
    rw [cutLift, if_neg fun h => hx (arcVertices_subset h)]
  have hu := (hcut.isSaturated_component u).2 _ (Finset.mem_image_of_mem _ ht) (p, none)
    (Finset.mem_image.2 ⟨p, het (by simp), hl p (by simp) hp⟩) h
  exact TriangleSurface.mem_vertices.2
    ⟨_, hu, Finset.mem_image.2 ⟨q, het (by simp), hl q (by simp) hq⟩⟩

section Spine

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [LinearOrder W]
  {R R₁ S' : Finset (Finset W)} {rank : Finset W → ℕ} {free : Finset W → Finset W}
  {ρ₁ ρ' : W → W} {ω₁ ω' : W → FreeGroup (W × W)} {M' : Finset W} {lab' : W → W × W}

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- The letter of a value that is a letter of the spine or its inverse. -/
theorem mem_spineLetters_of_value {g : FreeGroup (W × W)} {j : W × W}
    (h : g = 1 ∨ ∃ i ∈ spineLetters R free, g = FreeGroup.of i ∨ g = (FreeGroup.of i)⁻¹)
    (hj : g = FreeGroup.of j) : j ∈ spineLetters R free := by
  rcases h with h | ⟨i, hi, h | h⟩
  · exact absurd (h.symm.trans hj).symm (FreeGroup.of_ne_one j)
  · rwa [FreeGroup.of_injective (hj.symm.trans h)]
  · exact absurd (h.symm.trans hj) (inv_of_ne_of i j)

/-- **The discs of a spine.**  Cut at the midpoints of the letters, the components are discs with
one old vertex each, and ends of one class are in one of them. -/
theorem isLetteredSurface_spine (hK : IsCollapse R rank free)
    (hA₁ : IsAnchored R R₁ ρ₁) (hP₁ : HasUniqueWeights R₁) (hb₁ : (boundary R₁).Nonempty)
    (hχ₁ : eulerChar R₁ = eulerChar R)
    (hV : TriangleSurface.vertices R ⊆ TriangleSurface.vertices R₁)
    (hold : ∀ x ∈ TriangleSurface.vertices R, ρ₁ x = x ∧ ω₁ x = 1)
    (hval : ∀ e ∈ edges R₁, ∀ x ∈ e, ∀ y ∈ e,
      transfer (collapseValue R free) ρ₁ ω₁ x y = 1 ∨ ∃ i ∈ spineLetters R free,
        transfer (collapseValue R free) ρ₁ ω₁ x y = FreeGroup.of i ∨
          transfer (collapseValue R free) ρ₁ ω₁ x y = (FreeGroup.of i)⁻¹)
    (hlink : ∀ x ∈ TriangleSurface.vertices R₁, ∃ v ∈ TriangleSurface.vertices R,
      Relation.ReflTransGen (EdgeLinked ((edges R₁).filter fun e =>
        ∀ a ∈ e, ∀ b ∈ e, transfer (collapseValue R free) ρ₁ ω₁ a b = 1)) x v)
    (hends : ∀ i ∈ spineLetters R free, ((boundary R₁).filter fun e =>
      ∃ a ∈ e, ∃ b ∈ e, transfer (collapseValue R free) ρ₁ ω₁ a b = FreeGroup.of i).card = 2)
    (hS : IsSurface S') (hA : IsAnchored R S' ρ') (hcar : CarriesCocycles R S' ρ')
    (hc : IsConnected S') (hχ : eulerChar S' = eulerChar R₁)
    (hVS : TriangleSurface.vertices S' = TriangleSurface.vertices R₁ ∪ M')
    (hdisj : Disjoint (TriangleSurface.vertices R₁) M')
    (hkeep : ∀ x ∈ TriangleSurface.vertices R₁, ρ' x = ρ₁ x ∧ ω' x = ω₁ x)
    (hM : IsMarked S' (transfer (collapseValue R free) ρ' ω') M' lab')
    (hzero : ∀ e ∈ edges S', ∀ x ∈ e, ∀ y ∈ e, x ∉ M' → y ∉ M' →
      transfer (collapseValue R free) ρ' ω' x y = 1)
    (hmid : ∀ w ∈ M', ∃ a b, ({a, b} : Finset W) ∈ edges R₁ ∧
      transfer (collapseValue R free) ρ₁ ω₁ a b = FreeGroup.of (lab' w) ∧ w = midpoint ℝ a b ∧
        ρ' w = ρ₁ a ∧ ω' w = ω₁ a)
    (hbd : ∀ f, f ∈ boundary S' ↔ ∃ x y, ({x, y} : Finset W) ∈ boundary R₁ ∧
      ((transfer (collapseValue R free) ρ₁ ω₁ x y = 1 ∧ f = {x, y}) ∨
        (transfer (collapseValue R free) ρ₁ ω₁ x y ≠ 1 ∧ f = {midpoint ℝ x y, x})))
    (hkeep₁ : ∀ x y, ({x, y} : Finset W) ∈ edges R₁ →
      transfer (collapseValue R free) ρ₁ ω₁ x y = 1 → ({x, y} : Finset W) ∈ edges S') :
    IsLetteredSurface S' M' (transfer (collapseValue R free) ρ' ω') lab' (anchorClass id ρ' ω') ∧
      (∀ u ∈ cutSurface S' M' (transfer (collapseValue R free) ρ' ω'),
        IsDisc (component (cutSurface S' M' (transfer (collapseValue R free) ρ' ω')) u)) ∧
      ∀ z₁ z₂, IsEndLift S' M' (transfer (collapseValue R free) ρ' ω') z₁ →
        IsEndLift S' M' (transfer (collapseValue R free) ρ' ω') z₂ →
        cutClass (anchorClass id ρ' ω') lab' z₁ = cutClass (anchorClass id ρ' ω') lab' z₂ →
        ∀ u ∈ cutSurface S' M' (transfer (collapseValue R free) ρ' ω'),
          z₁ ∈ TriangleSurface.vertices
            (component (cutSurface S' M' (transfer (collapseValue R free) ρ' ω')) u) →
          z₂ ∈ TriangleSurface.vertices
            (component (cutSurface S' M' (transfer (collapseValue R free) ρ' ω')) u) := by
  classical
  set σ := collapseValue R free with hσdef
  set ψ₁ := transfer σ ρ₁ ω₁ with hψ₁def
  set ψ := transfer σ ρ' ω' with hψdef
  set L := anchorClass id ρ' ω' with hLdef
  have hσ : IsCocycle R σ := hK.isCocycle_collapseValue
  have hψ₁ : IsCocycle R₁ ψ₁ := hσ.transfer hA₁
  have hψ : IsCocycle S' ψ := hσ.transfer hA
  have hnotM : ∀ x ∈ TriangleSurface.vertices R₁, x ∉ M' := fun x hx =>
    Finset.disjoint_left.1 hdisj hx
  have hvbd : ∀ {e : Finset W}, e ∈ boundary R₁ → ∀ x ∈ e, x ∈ TriangleSurface.vertices R₁ :=
    fun {e} he x hx => by
      obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges he)
      exact TriangleSurface.mem_vertices.2 ⟨t, ht, het hx⟩
  have hmark : ∀ w ∈ M', w ∈ TriangleSurface.vertices (boundary S') → ∃ x y,
      ({x, y} : Finset W) ∈ boundary R₁ ∧ ψ₁ x y = FreeGroup.of (lab' w) ∧
        w = midpoint ℝ x y := by
    intro w hw hwb
    obtain ⟨f, hf, hwf⟩ := TriangleSurface.mem_vertices.1 hwb
    obtain ⟨x, y, hxy, h | h⟩ := (hbd f).1 hf
    · rw [h.2] at hwf
      exact absurd hw (hnotM w (hvbd hxy w hwf))
    · rw [h.2, Finset.mem_insert, Finset.mem_singleton] at hwf
      rcases hwf with hwf | rfl
      swap
      · exact absurd hw (hnotM w (hvbd hxy w (by simp)))
      obtain ⟨a, b, hab, hval', hwab, -, -⟩ := hmid w hw
      have hpair : ({a, b} : Finset W) = {x, y} :=
        hP₁.pair_eq_of_midpoint_eq hab (boundary_subset_edges hxy) (hwab.symm.trans hwf)
      exact ⟨a, b, hpair ▸ hxy, hval', hwab⟩
  have hlab : ∀ w ∈ M', w ∈ TriangleSurface.vertices (boundary S') →
      lab' w ∈ spineLetters R free := fun w hw hwb => by
    obtain ⟨x, y, hxy, hv, -⟩ := hmark w hw hwb
    exact mem_spineLetters_of_value (hval _ (boundary_subset_edges hxy) x (by simp) y (by simp)) hv
  have hpe : ∀ {a b c d : W}, ({a, b} : Finset W) = {c, d} → a = c ∧ b = d ∨ a = d ∧ b = c :=
    fun {a b c d} h => by
      rwa [← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair, Set.pair_eq_pair_iff] at h
  choose! ea eb hee hve hwe hρe hωe using hmid
  have hflat : HasFlatPotentials S' ψ :=
    hasFlatPotentials_of_loops hS hA hcar hσ fun w a h₀ h₁ ha hch hone θ hθ => by
      obtain ⟨n, hn⟩ := exists_movesWithin_of_collapseValue h₀ h₁ hch hone
      rw [hθ.walkProd_eq_of_movesWithin hn (fun x hx => by
        rwa [List.mem_singleton.1 hx]) (List.isChain_singleton a), walkProd_singleton]
  have hclass : ∀ e ∈ edges S', ∀ x ∈ e, ∀ y ∈ e,
      Multiplicative.ofAdd (L x + L y) = letterEnds (ψ x y) := fun e he x hx y hy =>
    ofAdd_anchorClass_add (φ := σ) (f := id) (ω := ω') hA (fun a b h => letterEnds_collapseValue h)
      he hx hy
  have hbne : (boundary S').Nonempty := by
    obtain ⟨e, he⟩ := hb₁
    obtain ⟨x, y, -, rfl⟩ :=
      Finset.card_eq_two.1 (TriangleSurface.mem_edges.1 (boundary_subset_edges he)).1
    by_cases h : ψ₁ x y = 1
    · exact ⟨_, (hbd {x, y}).2 ⟨x, y, he, .inl ⟨h, rfl⟩⟩⟩
    · exact ⟨_, (hbd _).2 ⟨x, y, he, .inr ⟨h, rfl⟩⟩⟩
  have hLS : IsLetteredSurface S' M' ψ lab' L := by
    refine ⟨hS, hc, hbne, hψ, hM, hzero, hflat, hclass, fun w hw hwb => ?_, fun i => ?_⟩
    · exact (Finset.mem_filter.1 (hlab w hw hwb)).2.1.ne
    · rcases ((M'.filter fun w => w ∈ TriangleSurface.vertices (boundary S') ∧ lab' w = i)
          ).eq_empty_or_nonempty with h | ⟨w₀, hw₀⟩
      · simp [h]
      obtain ⟨hw₀M, hw₀b, rfl⟩ := Finset.mem_filter.1 hw₀
      refine le_trans ?_ (hends _ (hlab w₀ hw₀M hw₀b)).le
      refine Finset.card_le_card_of_injOn (fun w => ({ea w, eb w} : Finset W)) ?_ ?_
      · intro w hw
        obtain ⟨hw, hwb, hl⟩ := Finset.mem_filter.1 hw
        obtain ⟨x, y, hxy, -, hwxy⟩ := hmark w hw hwb
        refine Finset.mem_filter.2 ⟨?_, ea w, by simp, eb w, by simp, (hve w hw).trans (by rw [hl])⟩
        show ({ea w, eb w} : Finset W) ∈ _
        rwa [hP₁.pair_eq_of_midpoint_eq (hee w hw) (boundary_subset_edges hxy)
          ((hwe w hw).symm.trans hwxy)]
      · intro w hw w' hw' heq
        rw [hwe w (Finset.mem_filter.1 hw).1, hwe w' (Finset.mem_filter.1 hw').1]
        rcases hpe heq with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
        · rw [e₁, e₂]
        · rw [e₁, e₂, midpoint_comm]
  -- the count
  set C := cutSurface S' M' ψ with hCdef
  have hcut : IsSurface C := isSurface_cutSurface hS hψ hM hzero
  have hnone : ∀ v ∈ TriangleSurface.vertices R₁, ∃ t ∈ C, (v, (none : Option Bool)) ∈ t := by
    intro v hv
    obtain ⟨t, ht, hvt⟩ := TriangleSurface.mem_vertices.1
      (show v ∈ TriangleSurface.vertices S' by rw [hVS]; exact Finset.mem_union_left _ hv)
    exact ⟨_, Finset.mem_image_of_mem _ ht, Finset.mem_image.2
      ⟨v, hvt, by rw [cutLift, if_neg fun h => hnotM v hv (arcVertices_subset h)]⟩⟩
  have hreach : ∀ {u : Finset (W × Option Bool)} {x : W}, x ∈ TriangleSurface.vertices R₁ →
      (x, (none : Option Bool)) ∈ TriangleSurface.vertices (component C u) →
      ∃ v ∈ TriangleSurface.vertices R,
        (v, (none : Option Bool)) ∈ TriangleSurface.vertices (component C u) ∧ L x = L v := by
    intro u x hx hxu
    obtain ⟨v, hv, hl⟩ := hlink x hx
    refine ⟨v, hv, ?_⟩
    have key : v ∈ TriangleSurface.vertices R₁ ∧
        (v, (none : Option Bool)) ∈ TriangleSurface.vertices (component C u) ∧ L x = L v := by
      clear hv
      induction hl with
      | refl => exact ⟨hx, hxu, rfl⟩
      | @tail p q _ hpq ih =>
        obtain ⟨hp, hpu, hLp⟩ := ih
        obtain ⟨e, he, hpe, hqe⟩ := hpq
        obtain ⟨he, hone⟩ := Finset.mem_filter.1 he
        rcases eq_or_ne p q with rfl | hne
        · exact ⟨hp, hpu, hLp⟩
        obtain rfl : e = {p, q} := (Finset.eq_of_subset_of_card_le
          (by simp [Finset.insert_subset_iff, hpe, hqe])
          (by rw [(TriangleSurface.mem_edges.1 he).1, Finset.card_pair hne])).symm
        obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 he
        have hq : q ∈ TriangleSurface.vertices R₁ :=
          TriangleSurface.mem_vertices.2 ⟨t, ht, het (by simp)⟩
        have he' := hkeep₁ p q he (hone p (by simp) q (by simp))
        refine ⟨hq, mem_component_of_edge hcut he' (hnotM p hp) (hnotM q hq) hpu, hLp.trans ?_⟩
        have h := hclass _ he' p (by simp) q (by simp)
        rw [hzero _ he' p (by simp) q (by simp) (hnotM p hp) (hnotM q hq), map_one,
          ofAdd_eq_one,
          add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self] at h
        exact h
    exact key.2
  -- an end of each component is an unmarked vertex of the boundary
  have hend : ∀ {u : Finset (W × Option Bool)}, u ∈ C → ∀ {z : W × Option Bool},
      IsEndLift S' M' ψ z → z ∈ TriangleSurface.vertices (component C u) →
      ∃ v ∈ TriangleSurface.vertices R,
        (v, (none : Option Bool)) ∈ TriangleSurface.vertices (component C u) ∧
          cutClass L lab' z = L v := by
    intro u hu z hz hzu
    suffices ∃ x ∈ TriangleSurface.vertices R₁, IsEndLift S' M' ψ (x, none) ∧
        (x, (none : Option Bool)) ∈ TriangleSurface.vertices (component C u) by
      obtain ⟨x, hx, hxe, hxu⟩ := this
      obtain ⟨v, hv, hvu, hL⟩ := hreach hx hxu
      exact ⟨v, hv, hvu, by
        rw [hLS.cutClass_eq hu hz hxe hzu hxu, cutClass, if_neg (by simp), add_zero, hL]⟩
    obtain ⟨hzb, hiff⟩ := hLS.isEndLift_iff.1 hz
    obtain ⟨w, o⟩ := z
    by_cases hw : w ∈ M'
    · obtain ⟨τ, rfl⟩ := Option.ne_none_iff_exists'.1 fun h => hiff.1 h hw
      obtain ⟨a, b, hab, hv, rfl⟩ := hmark w hw hzb
      have hne : ψ₁ a b ≠ 1 := by rw [hv]; exact FreeGroup.of_ne_one _
      -- the neighbour on the side of the end
      suffices ∃ x, x ∈ TriangleSurface.vertices R₁ ∧
          ({midpoint ℝ a b, x} : Finset W) ∈ boundary S' ∧
          (τ = true ↔ ψ (midpoint ℝ a b) x ≠ 1) by
        obtain ⟨x, hx, he, hside⟩ := this
        obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges he)
        have hl : cutLift S' M' ψ t (midpoint ℝ a b) = (midpoint ℝ a b, some τ) := by
          rw [cutLift, if_pos (mem_arcVertices_of_boundary hw hzb), Prod.mk.injEq,
            Option.some.injEq, Bool.eq_iff_iff, cutSide_eq hψ hzero ht (het (by simp))
              (het (by simp : x ∈ _)) (hnotM x hx)]
          exact ⟨rfl, hside.symm⟩
        have hxb : x ∈ TriangleSurface.vertices (boundary S') :=
          TriangleSurface.mem_vertices.2 ⟨_, he, by simp⟩
        refine ⟨x, hx, hLS.isEndLift_iff.2 ⟨hxb, by simp [hnotM x hx]⟩, ?_⟩
        have htu := (hcut.isSaturated_component u).2 _ (Finset.mem_image_of_mem _ ht) _
          (Finset.mem_image.2 ⟨_, het (by simp), hl⟩) hzu
        refine TriangleSurface.mem_vertices.2 ⟨_, htu, Finset.mem_image.2 ⟨x, het (by simp), ?_⟩⟩
        rw [cutLift, if_neg fun h => hnotM x hx (arcVertices_subset h)]
      have hab' := hee _ hw
      have hv' := hve _ hw
      have hw' := hwe _ hw
      have hρ := hρe _ hw
      have hω := hωe _ hw
      generalize ea (midpoint ℝ a b) = a', eb (midpoint ℝ a b) = b' at hab' hv' hw' hρ hω
      have hpair := hP₁.pair_eq_of_midpoint_eq hab' (boundary_subset_edges hab) hw'.symm
      have hab₁ : ({a', b'} : Finset W) ∈ boundary R₁ := hpair ▸ hab
      have hne' : ψ₁ a' b' ≠ 1 := by rw [hv']; exact FreeGroup.of_ne_one _
      have hne'' : ψ₁ b' a' ≠ 1 := by rw [hψ₁.inv]; exact inv_ne_one.2 hne'
      have ha := hvbd hab₁ a' (by simp)
      have hb := hvbd hab₁ b' (by simp)
      have hval' : ∀ x ∈ TriangleSurface.vertices R₁, ψ (midpoint ℝ a b) x = ψ₁ a' x :=
        fun x hx => by simp [hψdef, hψ₁def, transfer, hρ, hω, hkeep x hx]
      cases τ
      · refine ⟨a', ha, (hbd _).2 ⟨a', b', hab₁, .inr ⟨hne', by rw [hw']⟩⟩, ?_⟩
        simp [hval' a' ha, hψ₁.self]
      · refine ⟨b', hb, (hbd _).2 ⟨b', a', Finset.pair_comm a' b' ▸ hab₁,
          .inr ⟨hne'', by rw [midpoint_comm (R := ℝ) b' a', hw']⟩⟩, ?_⟩
        simp [hval' b' hb, hne']
    · obtain rfl : o = none := hiff.2 hw
      have hwS : w ∈ TriangleSurface.vertices S' := vertices_boundary_subset hzb
      rw [hVS, Finset.mem_union] at hwS
      exact ⟨w, hwS.resolve_right hw, hz, hzu⟩
  choose rep hrep hvrep using fun v : TriangleSurface.vertices R => hnone v (hV v.2)
  set reps := Finset.univ.image rep with hrepsdef
  have hsame : ∀ {u : Finset (W × Option Bool)}, ∀ v : TriangleSurface.vertices R,
      ((v : W), (none : Option Bool)) ∈ TriangleSurface.vertices (component C u) →
      rep v ∈ component C u := fun {u} v h =>
    (hcut.isSaturated_component u).2 _ (hrep v) _ (hvrep v) h
  have hcover : ∀ u ∈ C, ∃ v : TriangleSurface.vertices R, rep v ∈ component C u := by
    intro u hu
    obtain ⟨z, hz, hzu⟩ := (hLS.exists_end_mem hu).2
    obtain ⟨v, hv, hvu, -⟩ := hend hu hz hzu
    exact ⟨⟨v, hv⟩, hsame ⟨v, hv⟩ hvu⟩
  have hbC : ∀ u ∈ C, (boundary (component C u)).Nonempty := fun u hu => (hLS.exists_end_mem hu).1
  have hcount : (TriangleSurface.vertices R).card ≤ eulerChar C := by
    have h2 := two_mul_eulerChar_cutSurface hS hψ hM hzero
    rw [← hCdef] at h2
    have hmarks : 2 * (spineLetters R free).card ≤
        (M'.filter (· ∈ TriangleSurface.vertices (boundary S'))).card := by
      have hsum : ∑ i ∈ spineLetters R free,
          (M'.filter fun w => w ∈ TriangleSurface.vertices (boundary S') ∧ lab' w = i).card ≤
            (M'.filter (· ∈ TriangleSurface.vertices (boundary S'))).card := by
        rw [← Finset.card_biUnion fun i _ j _ hij => Finset.disjoint_left.2 fun w h h' =>
          hij ((Finset.mem_filter.1 h).2.2.symm.trans (Finset.mem_filter.1 h').2.2)]
        exact Finset.card_le_card (Finset.biUnion_subset.2 fun i _ =>
          Finset.monotone_filter_right _ fun w _ h => h.1)
      refine le_trans ?_ hsum
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← hends i hi]
      refine Finset.card_le_card_of_surjOn (fun w => ({ea w, eb w} : Finset W)) ?_
      intro e he
      obtain ⟨he, x, hx, y, hy, hxy⟩ := Finset.mem_filter.1 he
      have hne : x ≠ y := fun h => FreeGroup.of_ne_one i (by rw [← hxy, h, hψ₁.self])
      obtain rfl : e = {x, y} := (Finset.eq_of_subset_of_card_le
        (by simp [Finset.insert_subset_iff, hx, hy])
        (by rw [(TriangleSurface.mem_edges.1 (boundary_subset_edges he)).1,
          Finset.card_pair hne])).symm
      have hnx : ψ₁ x y ≠ 1 := by rw [hxy]; exact FreeGroup.of_ne_one _
      have hfb : ({midpoint ℝ x y, x} : Finset W) ∈ boundary S' :=
        (hbd _).2 ⟨x, y, he, .inr ⟨hnx, rfl⟩⟩
      have hwb : midpoint ℝ x y ∈ TriangleSurface.vertices (boundary S') :=
        TriangleSurface.mem_vertices.2 ⟨_, hfb, by simp⟩
      have hwM : midpoint ℝ x y ∈ M' := by
        have h := vertices_boundary_subset hwb
        rw [hVS, Finset.mem_union] at h
        exact h.resolve_left (hP₁.midpoint_notMem hne (boundary_subset_edges he))
      have hv := hve _ hwM
      have hpair := hP₁.pair_eq_of_midpoint_eq (hee _ hwM) (boundary_subset_edges he)
        (hwe _ hwM).symm
      refine ⟨midpoint ℝ x y, Finset.mem_filter.2 ⟨hwM, hwb, ?_⟩, hpair⟩
      rcases hpe hpair with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · rw [e₁, e₂] at hv
        exact FreeGroup.of_injective (hv.symm.trans hxy)
      · rw [e₁, e₂, hψ₁.inv x y, hxy] at hv
        exact absurd hv (inv_of_ne_of _ _)
    have hletters : (edges R \ R.image free).card ≤ (spineLetters R free).card := by
      refine Finset.card_le_card_of_surjOn (fun i => ({i.1, i.2} : Finset W)) fun e he => ?_
      obtain ⟨x, y, hxy, rfl⟩ :=
        Finset.card_eq_two.1 (TriangleSurface.mem_edges.1 (Finset.mem_sdiff.1 he).1).1
      have hmem : ∀ z ∈ ({x, y} : Finset W), z ∈ TriangleSurface.vertices R := fun z hz => by
        obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 (Finset.mem_sdiff.1 he).1
        exact TriangleSurface.mem_vertices.2 ⟨t, ht, het hz⟩
      rcases hxy.lt_or_gt with h | h
      · exact ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_product.2
          ⟨hmem x (by simp), hmem y (by simp)⟩, h, he⟩, rfl⟩
      · exact ⟨(y, x), Finset.mem_filter.2 ⟨Finset.mem_product.2
          ⟨hmem y (by simp), hmem x (by simp)⟩, h, Finset.pair_comm x y ▸ he⟩,
          Finset.pair_comm y x⟩
    have hedges := card_edges_eq (T := R) (rank := rank) (free := free) hK.free_spec
    have hχR : eulerChar R = (TriangleSurface.vertices R).card - (edges R).card + R.card := rfl
    omega
  have hcards : reps.card ≤ (TriangleSurface.vertices R).card :=
    Finset.card_image_le.trans (by simp)
  obtain ⟨hle, hall⟩ := forall_component_isDisc hcut hbC (R := reps) fun u hu => by
    obtain ⟨v, hv⟩ := hcover u hu
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ v), hv⟩
  have hdiscs := hall (by omega)
  refine ⟨hLS, hdiscs, fun z₁ z₂ h₁ h₂ hcls u hu hz₁ => ?_⟩
  obtain ⟨u₂, hu₂, hz₂⟩ := exists_component_mem_vertices h₂.1
  obtain ⟨v₁, hv₁, hvu₁, hL₁⟩ := hend hu h₁ hz₁
  obtain ⟨v₂, hv₂, hvu₂, hL₂⟩ := hend hu₂ h₂ hz₂
  have hLv : ∀ v ∈ TriangleSurface.vertices R, L v = Pi.single v 1 := fun v hv => by
    simp [hLdef, anchorClass, hkeep v (hV hv), hold v hv]
  have hv : v₁ = v₂ := by
    by_contra hne
    have h := congrFun ((hLv v₁ hv₁).symm.trans (hL₁.symm.trans (hcls.trans
      (hL₂.trans (hLv v₂ hv₂))))) v₁
    simp [Pi.single_eq_of_ne hne] at h
  subst hv
  have e₁ := hsame ⟨v₁, hv₁⟩ hvu₁
  have e₂ := hsame ⟨v₁, hv₁⟩ hvu₂
  obtain ⟨t, ht, hzt⟩ := TriangleSurface.mem_vertices.1 hz₂
  refine TriangleSurface.mem_vertices.2 ⟨t, mem_component.2 ⟨(mem_component.1 ht).1, ?_⟩, hzt⟩
  exact ((mem_component.1 e₁).2.trans (reflTransGen_adj_symm (mem_component.1 e₂).2)).trans
    (mem_component.1 ht).2

end Spine

end LowDimensionalTopology.Tower
