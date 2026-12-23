import Canon.Lemmas.FactorizationHomology.FinsuppColimit
import Canon.Lemmas.FactorizationHomology.PlanePoints
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Exactness for chains on the components of a union

For an abelian group `A`, the finitely supported functions to `A` on the connected components of a
space are its homology in degree zero.  For a union of two open parts the sequence of the
intersection, the parts and the union is exact: chains on the parts whose images cancel come from
the intersection.  For surfaces the components are those of the points covered by planes.

## Main definitions and results

* `Checks.ComponentsExact.exists_mapDomain_eq_of_add_eq_zero`: exactness for spaces.
* `Checks.ComponentsExact.Chains A M`, `Checks.ComponentsExact.push A g`: the chains of a surface
  and the action of a morphism.
* `Checks.ComponentsExact.exists_add_eq`, `Checks.ComponentsExact.exists_push_eq`: exactness for
  surfaces.
-/

open Set Topology CategoryTheory FactorizationHomology

namespace Checks.ComponentsExact

/-- **Exactness in degree zero.**  Let a space be the union of the images of two open embeddings of
locally connected spaces.  If the images of two chains on the parts cancel, the chains come, with
opposite signs, from one chain on a space that covers the intersection. -/
theorem exists_mapDomain_eq_of_add_eq_zero {X L R N A : Type*} [TopologicalSpace X]
    [TopologicalSpace L] [TopologicalSpace R] [TopologicalSpace N] [LocallyConnectedSpace L]
    [LocallyConnectedSpace R] [AddCommGroup A] {φ : L → X} {ψ : R → X} (hφ : IsOpenEmbedding φ)
    (hψ : IsOpenEmbedding ψ) (hcov : ∀ x, x ∈ range φ ∨ x ∈ range ψ) {a : N → L} {b : N → R}
    (ha : Continuous a) (hb : Continuous b) (hN : ∀ z w, φ z = ψ w → ∃ n, a n = z ∧ b n = w)
    {l : ConnectedComponents L →₀ A} {r : ConnectedComponents R →₀ A}
    (h : l.mapDomain hφ.continuous.connectedComponentsMap +
      r.mapDomain hψ.continuous.connectedComponentsMap = 0) :
    ∃ n : ConnectedComponents N →₀ A, n.mapDomain ha.connectedComponentsMap = l ∧
      n.mapDomain hb.connectedComponentsMap = -r := by
  let H : AddSubgroup ((ConnectedComponents L →₀ A) × (ConnectedComponents R →₀ A)) :=
    ((Finsupp.mapDomain.addMonoidHom (M := A) ha.connectedComponentsMap).prod
      (-Finsupp.mapDomain.addMonoidHom (M := A) hb.connectedComponentsMap)).range
  let q := QuotientAddGroup.mk' H
  let α (c : ConnectedComponents L) := q.comp ((AddMonoidHom.inl _ _).comp
    (Finsupp.singleAddHom (M := A) c))
  let β (c : ConnectedComponents R) := q.comp ((AddMonoidHom.inr _ _).comp
    (Finsupp.singleAddHom (M := A) c))
  have hαβ (n : N) : α (ConnectedComponents.mk (a n)) = β (ConnectedComponents.mk (b n)) := by
    refine AddMonoidHom.ext fun m => (QuotientAddGroup.eq_iff_sub_mem).2 ?_
    refine ⟨Finsupp.single (ConnectedComponents.mk n) m, Prod.ext ?_ ?_⟩
    · change Finsupp.mapDomain _ _ = Finsupp.single (M := A) _ _ - 0
      rw [Finsupp.mapDomain_single, sub_zero]
      rfl
    · change -Finsupp.mapDomain _ _ = 0 - Finsupp.single (M := A) _ _
      rw [Finsupp.mapDomain_single, zero_sub]
      rfl
  have hex (x : X) : ∃ v, (∀ z, φ z = x → v = α (ConnectedComponents.mk z)) ∧
      ∀ w, ψ w = x → v = β (ConnectedComponents.mk w) := by
    rcases hcov x with ⟨z, rfl⟩ | ⟨w, rfl⟩
    · refine ⟨α (ConnectedComponents.mk z), fun z' hz => by rw [hφ.injective hz], fun w hw => ?_⟩
      obtain ⟨n, rfl, rfl⟩ := hN z w hw.symm
      exact hαβ n
    · refine ⟨β (ConnectedComponents.mk w), fun z hz => ?_, fun w' hw => by rw [hψ.injective hw]⟩
      obtain ⟨n, rfl, rfl⟩ := hN z w hz
      exact (hαβ n).symm
  choose v hv hv' using hex
  have hloc : IsLocallyConstant v := by
    refine (IsLocallyConstant.iff_exists_open v).2 fun x => ?_
    rcases hcov x with ⟨z, rfl⟩ | ⟨w, rfl⟩
    · refine ⟨φ '' connectedComponent z, hφ.isOpenMap _ isOpen_connectedComponent,
        mem_image_of_mem φ mem_connectedComponent, ?_⟩
      rintro _ ⟨z', hz', rfl⟩
      rw [hv _ z' rfl, hv _ z rfl, ConnectedComponents.coe_eq_coe'.2 hz']
    · refine ⟨ψ '' connectedComponent w, hψ.isOpenMap _ isOpen_connectedComponent,
        mem_image_of_mem ψ mem_connectedComponent, ?_⟩
      rintro _ ⟨w', hw', rfl⟩
      rw [hv' _ w' rfl, hv' _ w rfl, ConnectedComponents.coe_eq_coe'.2 hw']
  let d : ConnectedComponents X → A →+ _ ⧸ H := Quotient.lift v fun x y hxy =>
    hloc.apply_eq_of_isPreconnected isPreconnected_connectedComponent mem_connectedComponent
      (hxy ▸ mem_connectedComponent)
  let D := Finsupp.liftAddHom d
  have hL : D.comp (Finsupp.mapDomain.addMonoidHom (M := A) hφ.continuous.connectedComponentsMap) =
      q.comp (AddMonoidHom.inl _ _) := by
    refine Finsupp.addHom_ext fun c m => ?_
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    change D (Finsupp.mapDomain _ _) = α (ConnectedComponents.mk z) m
    rw [Finsupp.mapDomain_single, Finsupp.liftAddHom_apply_single, ← hv _ z rfl]
    rfl
  have hR : D.comp (Finsupp.mapDomain.addMonoidHom (M := A) hψ.continuous.connectedComponentsMap) =
      q.comp (AddMonoidHom.inr _ _) := by
    refine Finsupp.addHom_ext fun c m => ?_
    obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
    change D (Finsupp.mapDomain _ _) = β (ConnectedComponents.mk w) m
    rw [Finsupp.mapDomain_single, Finsupp.liftAddHom_apply_single, ← hv' _ w rfl]
    rfl
  have key : q (l, r) = 0 := by
    have h1 := DFunLike.congr_fun hL l
    have h2 := DFunLike.congr_fun hR r
    have h3 : D _ = D 0 := congrArg D h
    rw [map_add, map_zero] at h3
    have h4 : ((l, r) : (ConnectedComponents L →₀ A) × (ConnectedComponents R →₀ A)) =
      AddMonoidHom.inl _ _ l + AddMonoidHom.inr _ _ r := by simp
    rw [h4, map_add]
    exact (congrArg₂ (· + ·) h1 h2).symm.trans h3
  obtain ⟨n, hn⟩ := (QuotientAddGroup.eq_zero_iff _).1 key
  exact ⟨n, congrArg Prod.fst hn, neg_eq_iff_eq_neg.1 (congrArg Prod.snd hn)⟩

variable {s : Bool} {N₀ N₁ N₂ N : Surface.{0} s}

/-- The points covered by planes form a locally connected space. -/
instance locallyConnectedSpace_planePoints (M : Surface.{0} s) :
    LocallyConnectedSpace M.planePoints := by
  refine locallyConnectedSpace_iff_subsets_isOpen_isConnected.2 fun x U hU => ?_
  obtain ⟨O, hOU, hO, hx⟩ := mem_nhds_iff.1 hU
  obtain ⟨φ, hφ, hφO⟩ := Surface.exists_hom_plane_mem_range_subset hO hx
  refine ⟨_, hφO.trans hOU, (Surface.isOpenEmbedding_planePointsMap φ).isOpen_range, hφ,
    ⟨x, hφ⟩, ?_⟩
  have : PreconnectedSpace (Surface.plane.{0} s).planePoints := by
    refine Subtype.preconnectedSpace ?_
    rw [Surface.planePoints_eq_top (M := Surface.plane.{0} s)
      (Surface.IsDiskUnion.of_mem_models (Finset.mem_singleton_self ∅))]
    exact isPreconnected_univ
  exact isPreconnected_range (Surface.planePointsMap φ).continuous

/-- A point covered by planes that lies in the image of a morphism is the image of such a point. -/
theorem mem_range_planePointsMap (g : N₁ ⟶ N) {x : N.planePoints}
    (hx : x.1 ∈ range (Surface.Hom.toContinuousMap g)) :
    x ∈ range (Surface.planePointsMap g) := by
  obtain ⟨φ, ⟨y, rfl⟩, hφ⟩ := Surface.exists_hom_plane_mem_range_subset
    ((Surface.Hom.isOpenEmbedding g).isOpen_range.preimage continuous_subtype_val) hx
  obtain ⟨ψ, rfl⟩ := Surface.exists_comp_eq_of_range_subset g φ (by
    rintro _ ⟨z, rfl⟩
    have hz : z ∈ (Surface.plane.{0} s).planePoints :=
      Surface.mem_planePoints_iff.2 ⟨𝟙 _, z, by rw [Surface.Hom.toContinuousMap_id]; rfl⟩
    exact hφ ⟨⟨z, hz⟩, rfl⟩)
  exact ⟨Surface.planePointsMap ψ y, (Surface.planePointsMap_comp ψ g y).symm⟩

variable (A : Type)

/-- The chains of a surface: the finitely supported functions on the components of its points
covered by planes. -/
abbrev Chains [AddCommMonoid A] (M : Surface.{0} s) : Type :=
  ConnectedComponents M.planePoints →₀ A

/-- The action of a morphism on chains. -/
noncomputable def push [AddCommMonoid A] (g : N₁ ⟶ N) : Chains A N₁ →+ Chains A N :=
  Finsupp.mapDomain.addMonoidHom (Surface.planePointsMap g).continuous.connectedComponentsMap

variable {A}

/-- The action of a composite. -/
theorem push_comp [AddCommMonoid A] (g : N₁ ⟶ N₂) (h : N₂ ⟶ N) (x : Chains A N₁) :
    push A (g ≫ h) x = push A h (push A g x) :=
  (finsuppFunctor A).map_comp_apply ((Surface.planeComponents s).map g)
    ((Surface.planeComponents s).map h) x ▸ congrArg (fun k => (finsuppFunctor A).map k x)
      ((Surface.planeComponents s).map_comp g h)

/-- A chain on a union of two parts is a sum of chains on the parts. -/
theorem exists_add_eq [AddCommMonoid A] {g₁ : N₁ ⟶ N} {g₂ : N₂ ⟶ N}
    (hcov : ∀ x, x ∈ range (Surface.Hom.toContinuousMap g₁) ∨
      x ∈ range (Surface.Hom.toContinuousMap g₂)) (x : Chains A N) :
    ∃ a b, push A g₁ a + push A g₂ b = x := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨a', b', rfl⟩ := hy
    exact ⟨a + a', b + b', by simp only [map_add]; abel⟩
  | single c m =>
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases hcov x.1 with h | h
    · obtain ⟨y, rfl⟩ := mem_range_planePointsMap g₁ h
      exact ⟨Finsupp.single (ConnectedComponents.mk y) m, 0, by
        rw [map_zero, add_zero]
        exact Finsupp.mapDomain_single⟩
    · obtain ⟨y, rfl⟩ := mem_range_planePointsMap g₂ h
      exact ⟨0, Finsupp.single (ConnectedComponents.mk y) m, by
        rw [map_zero, zero_add]
        exact Finsupp.mapDomain_single⟩

/-- **Exactness for surfaces.**  Chains on two parts that cover a surface come, with opposite signs,
from the intersection if their images cancel. -/
theorem exists_push_eq [AddCommGroup A] {g₁ : N₁ ⟶ N} {g₂ : N₂ ⟶ N}
    (hcov : ∀ x, x ∈ range (Surface.Hom.toContinuousMap g₁) ∨
      x ∈ range (Surface.Hom.toContinuousMap g₂)) {h₁ : N₀ ⟶ N₁} {h₂ : N₀ ⟶ N₂}
    (hN : ∀ z w, Surface.Hom.toContinuousMap g₁ z = Surface.Hom.toContinuousMap g₂ w →
      ∃ n, Surface.Hom.toContinuousMap h₁ n = z ∧ Surface.Hom.toContinuousMap h₂ n = w)
    {a : Chains A N₁} {b : Chains A N₂} (hab : push A g₁ a + push A g₂ b = 0) :
    ∃ n, push A h₁ n = a ∧ push A h₂ n = -b := by
  refine exists_mapDomain_eq_of_add_eq_zero (Surface.isOpenEmbedding_planePointsMap g₁)
    (Surface.isOpenEmbedding_planePointsMap g₂) (fun x => (hcov x.1).imp
      (mem_range_planePointsMap g₁) (mem_range_planePointsMap g₂))
    (Surface.planePointsMap h₁).continuous (Surface.planePointsMap h₂).continuous
    (fun z w hzw => ?_) hab
  obtain ⟨n, hn₁, hn₂⟩ := hN z.1 w.1 (congrArg Subtype.val hzw)
  obtain ⟨n', rfl⟩ := mem_range_planePointsMap h₁ ⟨n, hn₁⟩
  obtain rfl : n = n'.1 := (Surface.Hom.isOpenEmbedding h₁).injective hn₁
  exact ⟨n', rfl, Subtype.ext hn₂⟩

end Checks.ComponentsExact
