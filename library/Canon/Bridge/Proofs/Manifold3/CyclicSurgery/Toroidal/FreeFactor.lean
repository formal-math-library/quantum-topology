/-
The fundamental groups of the two sides of a compressed torus in a space with cyclic group.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.DiscComplement
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The two sides of a compressed torus

Let a bicollared torus cut a space with cyclic fundamental group into the sides `A` and `B`, and
let the first coordinate circle bound a thick disc in `A`.  The group of the space maps onto the
free product of the group of `A` less the disc and the group of `B` with the circle killed, so one
of the two is trivial and the other cyclic.

## Main results

* `Manifold3.CyclicSurgery.IsTorusCut.exists_monoidHom`: homomorphisms of the sides glue.
* `Manifold3.CyclicSurgery.IsTorusCut.groups_of_disc`
-/

noncomputable section

open Set Topology Function Metric

namespace Manifold3.CyclicSurgery.IsTorusCut

variable {W : Type} [TopologicalSpace W] {e : (Circle × Circle) × ℝ → W} {A B : Set W}

/-- The second side with the collar retracts onto the second side. -/
theorem exists_retraction_right (hc : IsTorusCut e A B) :
    ∃ r : C(↥(B ∪ range e), B), ∀ p : ↥(B ∪ range e), (p : W) ∈ B → (r p : W) = p := by
  have h : range (fun p : (Circle × Circle) × ℝ => e (p.1, -p.2)) = range e :=
    ((Equiv.refl _).prodCongr (Equiv.neg ℝ)).surjective.range_comp e
  have := hc.symm.exists_retraction
  rwa [h] at this

/-- **Homomorphisms of the two sides** which agree on the torus extend to the whole space. -/
theorem exists_monoidHom [PathConnectedSpace W] (hc : IsTorusCut e A B) {H : Type*} [Group H]
    (f : FundamentalGroup A (hc.leftTorus (1, 1)) →* H)
    (g : FundamentalGroup B (hc.rightTorus (1, 1)) →* H)
    (hfg : ∀ P, f (FundamentalGroup.map hc.leftTorus (1, 1) P) =
      g (FundamentalGroup.map hc.rightTorus (1, 1) P)) :
    ∃ ψ : FundamentalGroup W (e ((1, 1), 0)) →* H,
      (∀ a, ψ (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, W))
        (hc.leftTorus (1, 1)) a) = f a) ∧
      ∀ b, ψ (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, W))
        (hc.rightTorus (1, 1)) b) = g b := by
  have := hc.pathConnectedSpace_left
  have := hc.pathConnectedSpace_right
  have he := hc.isOpenEmbedding
  have hR : (A ∪ range e) ∩ (B ∪ range e) = range e := by
    refine subset_antisymm ?_ (subset_inter subset_union_right subset_union_right)
    rintro x ⟨hx, hx'⟩
    rcases hx with hx | hx
    · rcases hx' with hx' | hx'
      · obtain ⟨y, hy⟩ := hc.inter_eq.subset ⟨hx, hx'⟩
        exact ⟨(y, 0), hy⟩
      · exact hx'
    · exact hx
  have hopen : ∀ (C D : Set W), IsClosed D → C ∪ D = univ → C ∩ D ⊆ range e →
      IsOpen (C ∪ range e) := by
    intro C D hD hu hi
    rw [show C ∪ range e = Dᶜ ∪ range e from Set.ext fun x => ⟨fun h => h.elim (fun hC =>
      (em (x ∈ D)).elim (fun hxD => Or.inr (hi ⟨hC, hxD⟩)) Or.inl) Or.inr,
      fun h => h.elim (fun hxD => Or.inl ((eq_univ_iff_forall.1 hu x).resolve_right hxD)) Or.inr⟩]
    exact hD.isOpen_compl.union he.isOpen_range
  have hi : A ∩ B ⊆ range e := fun x hx => by
    obtain ⟨y, hy⟩ := hc.inter_eq.subset hx
    exact ⟨(y, 0), hy⟩
  have hA' : IsOpen (A ∪ range e) := hopen A B hc.isClosed_right hc.union_eq hi
  have hB' : IsOpen (B ∪ range e) :=
    hopen B A hc.isClosed_left ((union_comm B A).trans hc.union_eq) (inter_comm B A ▸ hi)
  have hRc : IsPathConnected (range e) := isPathConnected_range he.continuous
  have hmemA : e ((1, 1), 0) ∈ A := (hc.mem_left_iff ((1, 1), 0)).2 le_rfl
  have hmemB : e ((1, 1), 0) ∈ B := (hc.mem_right_iff ((1, 1), 0)).2 le_rfl
  have hAc : IsPathConnected (A ∪ range e) := (isPathConnected_iff_pathConnectedSpace.2
    inferInstance).union hRc ⟨_, hmemA, mem_range_self _⟩
  have hBc : IsPathConnected (B ∪ range e) := (isPathConnected_iff_pathConnectedSpace.2
    inferInstance).union hRc ⟨_, hmemB, mem_range_self _⟩
  obtain ⟨rA, hrA⟩ := hc.exists_retraction
  obtain ⟨rB, hrB⟩ := hc.exists_retraction_right
  let inclA : C(A, ↥(A ∪ range e)) := ContinuousMap.inclusion subset_union_left
  let inclB : C(B, ↥(B ∪ range e)) := ContinuousMap.inclusion subset_union_left
  have hrA₀ : rA (inclA (hc.leftTorus (1, 1))) = hc.leftTorus (1, 1) := Subtype.ext (hrA _ hmemA)
  have hrB₀ : rB (inclB (hc.rightTorus (1, 1))) = hc.rightTorus (1, 1) :=
    Subtype.ext (hrB _ hmemB)
  let fA := f.comp (FundamentalGroup.mapOfEq rA hrA₀)
  let fB := g.comp (FundamentalGroup.mapOfEq rB hrB₀)
  let i₀ : C(Circle × Circle, ↥((A ∪ range e) ∩ (B ∪ range e))) :=
    ⟨fun x => ⟨e (x, 0), Or.inr (mem_range_self _), Or.inr (mem_range_self _)⟩,
      (he.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  have hi₀ : Surjective (FundamentalGroup.map i₀ ((1 : Circle), (1 : Circle))) := by
    let H : (Circle × Circle) × ℝ ≃ₜ ↥((A ∪ range e) ∩ (B ∪ range e)) :=
      he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hR.symm)
    intro c
    obtain ⟨c', hc'⟩ := (FundamentalGroup.map_homeomorph_bijective H (((1, 1), (0 : ℝ)))).2 c
    obtain ⟨P, hP⟩ := (FundamentalGroup.fstMulEquiv ((1 : Circle), (1 : Circle))
      (0 : ℝ)).symm.surjective c'
    refine ⟨P, ?_⟩
    rw [← hc', ← hP]
    exact FundamentalGroup.map_comp_apply
      (H : C((Circle × Circle) × ℝ, ↥((A ∪ range e) ∩ (B ∪ range e))))
      (ContinuousMap.prodMk (ContinuousMap.id _) (ContinuousMap.const _ (0 : ℝ))) _ P
  obtain ⟨ψ, ⟨hψA, hψB⟩, -⟩ := FundamentalGroup.existsUnique_monoidHom_of_isOpen_union hA' hB'
    (by rw [union_union_union_comm, hc.union_eq, univ_union]) hAc hBc
    (hR.symm ▸ hRc) (Or.inl hmemA) (Or.inl hmemB) fA fB fun c => by
      obtain ⟨P, rfl⟩ := hi₀ c
      have e₁ : FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) _
          (FundamentalGroup.map i₀ (1, 1) P) =
            FundamentalGroup.map (inclA.comp hc.leftTorus) (1, 1) P :=
        (FundamentalGroup.map_comp_apply _ i₀ _ P).symm
      have e₂ : FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) _
          (FundamentalGroup.map i₀ (1, 1) P) =
            FundamentalGroup.map (inclB.comp hc.rightTorus) (1, 1) P :=
        (FundamentalGroup.map_comp_apply _ i₀ _ P).symm
      refine ((congrArg fA e₁).trans ?_).trans (congrArg fB e₂).symm
      refine ((congrArg f (FundamentalGroup.mapOfEq_map_apply (g := rA)
        (f := inclA.comp hc.leftTorus) (k := hc.leftTorus)
        (ContinuousMap.ext fun x => Subtype.ext (hrA _ (hc.leftTorus x).2)) hrA₀ P)).trans
        (hfg P)).trans (congrArg g
        (FundamentalGroup.mapOfEq_map_apply (g := rB) (f := inclB.comp hc.rightTorus)
        (k := hc.rightTorus)
        (ContinuousMap.ext fun x => Subtype.ext (hrB _ (hc.rightTorus x).2)) hrB₀ P)).symm
  let vA : C(↥(A ∪ range e), W) := ⟨Subtype.val, continuous_subtype_val⟩
  let vB : C(↥(B ∪ range e), W) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨ψ, fun a => ?_, fun b => ?_⟩
  · refine ((congrArg ψ (FundamentalGroup.map_comp_apply vA inclA _ a)).trans
      (DFunLike.congr_fun hψA (FundamentalGroup.map inclA _ a))).trans
      (congrArg f ((FundamentalGroup.mapOfEq_map_apply (g := rA) (f := inclA)
        (k := ContinuousMap.id A) (ContinuousMap.ext fun x => Subtype.ext (hrA _ x.2)) hrA₀
        a).trans (FundamentalGroup.map_id_apply _ _)))
  · refine ((congrArg ψ (FundamentalGroup.map_comp_apply vB inclB _ b)).trans
      (DFunLike.congr_fun hψB (FundamentalGroup.map inclB _ b))).trans
      (congrArg g ((FundamentalGroup.mapOfEq_map_apply (g := rB) (f := inclB)
        (k := ContinuousMap.id B) (ContinuousMap.ext fun x => Subtype.ext (hrB _ x.2)) hrB₀
        b).trans (FundamentalGroup.map_id_apply _ _)))

/-- **The sides of a compressed torus.**  The circle dies in the first side; what is left of that
side when the torus is killed is cyclic; and either the torus carries the group of the first side
or the second side with the circle killed has trivial group. -/
theorem groups_of_disc [T2Space W] [PathConnectedSpace W] (hc : IsTorusCut e A B)
    {d : ℂ × ℝ → W} (hd : IsOpenEmbedding d) (hA : ∀ p, d p ∈ A ↔ ‖p.1‖ ≤ 1)
    (hlev : ∀ p, d p ∈ range (fun x => e (x, 0)) ↔ ‖p.1‖ = 1) {b : Circle} (hb : b ≠ 1)
    (hrim : ∀ ζ : Circle, e ((ζ, b), 0) = d ((ζ : ℂ), 0))
    [IsCyclic (FundamentalGroup W (e ((1, 1), 0)))] :
    FundamentalGroup.map hc.leftTorus (1, 1) circleClass = 1 ∧
      (∀ (G : Type) [Group G] (φ : FundamentalGroup A (hc.leftTorus (1, 1)) →* G),
        φ.comp (FundamentalGroup.map hc.leftTorus (1, 1)) = 1 → IsCyclic φ.range) ∧
      (Surjective (FundamentalGroup.map hc.leftTorus (1, 1)) ∨
        ∀ (G : Type) [Group G] (φ : FundamentalGroup B (hc.rightTorus (1, 1)) →* G),
          φ (FundamentalGroup.map hc.rightTorus (1, 1) circleClass) = 1 → φ = 1) := by
  obtain ⟨hcirc, K, _, j, γ, hgen, hex, hext⟩ :=
    hc.exists_free_splitting hd hA hlev hb hrim
  set ιA := FundamentalGroup.map hc.leftTorus ((1 : Circle), (1 : Circle))
  set ιB := FundamentalGroup.map hc.rightTorus ((1 : Circle), (1 : Circle))
  let N := Subgroup.normalClosure {ιB circleClass}
  let q := QuotientGroup.mk' N
  have hql : q (ιB circleClass) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
  let Γ := Monoid.Coprod K (FundamentalGroup B (hc.rightTorus (1, 1)) ⧸ N)
  -- the first side in the free product
  obtain ⟨ΨA, hΨj, hΨγ⟩ := hex Γ Monoid.Coprod.inl (Monoid.Coprod.inr (q (ιB γ)))
  have hΨtor : ∀ P, ΨA (ιA P) = Monoid.Coprod.inr (q (ιB P)) := by
    intro P
    obtain ⟨m, n, rfl⟩ := hgen P
    rw [map_mul ιA, map_zpow ιA, map_zpow ιA, hcirc, one_zpow, one_mul, map_zpow ΨA, hΨγ,
      map_mul ιB, map_zpow ιB, map_zpow ιB, map_mul q, map_zpow q, map_zpow q, hql, one_zpow,
      one_mul, map_zpow]
  -- the whole space in the free product
  obtain ⟨ψ, hψA, hψB⟩ := hc.exists_monoidHom ΨA ((Monoid.Coprod.inr : _ →* Γ).comp q) hΨtor
  -- it is onto
  have hinl : ∀ a, ∃ w, ψ w = Monoid.Coprod.inl a := fun a =>
    ⟨_, (hψA (j a)).trans (DFunLike.congr_fun hΨj a)⟩
  have hinr : ∀ a, ∃ w, ψ w = Monoid.Coprod.inr a := fun a => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N a
    exact ⟨_, hψB a⟩
  have hΓ : IsCyclic Γ := isCyclic_of_surjective ψ fun x => by
    induction x using Monoid.Coprod.induction_on with
    | inl a => exact hinl a
    | inr a => exact hinr a
    | mul x y hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u * v, map_mul ψ u v⟩
  have hK : IsCyclic K := isCyclic_of_surjective (Monoid.Coprod.fst :
    Monoid.Coprod K (FundamentalGroup B (hc.rightTorus (1, 1)) ⧸ N) →* K) fun a =>
      ⟨Monoid.Coprod.inl a, Monoid.Coprod.fst_apply_inl a⟩
  refine ⟨hcirc, fun G _ φ hφ => ?_, ?_⟩
  · -- a map which kills the torus factors through the first side less the disc
    have hγ : φ (ιA γ) = 1 := DFunLike.congr_fun hφ γ
    obtain ⟨Ψ, hΨ, hΨ'⟩ := hex (φ.comp j).range (φ.comp j).rangeRestrict 1
    have h := hext G ((φ.comp j).range.subtype.comp Ψ) φ
      (by rw [MonoidHom.comp_assoc, hΨ]; rfl)
      (by show ((Ψ (ιA γ) : (φ.comp j).range) : G) = φ (ιA γ); rw [hΨ', hγ]; rfl)
    refine isCyclic_of_surjective (φ.rangeRestrict.comp j) fun y => ?_
    obtain ⟨y, w, rfl⟩ := y
    obtain ⟨a, ha⟩ := (Ψ w).2
    exact ⟨a, Subtype.ext (ha.trans (DFunLike.congr_fun h w))⟩
  rcases Monoid.Coprod.subsingleton_or_subsingleton _ _ hΓ with hK1 | hQ1
  · left
    intro x
    obtain ⟨Ψ, -, hΨ'⟩ := hex ιA.range 1 ⟨ιA γ, γ, rfl⟩
    have h := hext _ (ιA.range.subtype.comp Ψ) (MonoidHom.id _)
      (MonoidHom.ext fun a => by rw [Subsingleton.elim a 1, map_one, map_one])
      (congrArg Subtype.val hΨ')
    obtain ⟨P, hP⟩ := (Ψ x).2
    exact ⟨P, hP.trans (DFunLike.congr_fun h x)⟩
  · refine Or.inr fun G _ φ hφ => MonoidHom.ext fun x => ?_
    have hN : N ≤ φ.ker := Subgroup.normalClosure_le_normal (by
      intro y hy
      rw [mem_singleton_iff.1 hy]
      exact hφ)
    exact hN ((QuotientGroup.eq_one_iff x).1 (Subsingleton.elim _ _))

end Manifold3.CyclicSurgery.IsTorusCut
