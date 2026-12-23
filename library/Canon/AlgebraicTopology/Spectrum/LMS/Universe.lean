import Canon.AlgebraicTopology.Spectrum.Basic
import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Universe
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.ClosedSubgroup


universe w w' u u'

open Module

namespace CoordinateFree.GUniverse

variable {G : Type w} [Group G] [TopologicalSpace G] {H : Type w'} [Group H] [TopologicalSpace H]
  {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {U' : Type u'} [NormedAddCommGroup U'] [InnerProductSpace ℝ U']
  (𝒰 : GUniverse G U) (𝒰' : GUniverse G U')

structure TrivialSummand where
  carrier : Submodule ℝ U
  act_eq : ∀ g, ∀ u ∈ carrier, 𝒰.act g u = u
  rank_eq : Module.rank ℝ carrier = Cardinal.aleph0

structure IndexingSequence where
  space : ℕ → Submodule ℝ U
  space_mem : ∀ n, space n ∈ 𝒰.indexingSet.carrier
  monotone_space : Monotone space
  space_zero : space 0 = ⊥
  exists_mem : ∀ u : U, ∃ n, u ∈ space n

structure IndexingSet where
  carrier : Set (Submodule ℝ U)
  subset_indexingSet : carrier ⊆ 𝒰.indexingSet.carrier
  exists_indexingSequence : ∃ s : 𝒰.IndexingSequence, ∀ n, s.space n ∈ carrier

noncomputable def standardIndexingSet : 𝒰.IndexingSet where
  carrier := 𝒰.indexingSet.carrier
  subset_indexingSet := subset_rfl
  exists_indexingSequence := by
    classical
    let b := Basis.ofVectorSpace ℝ U
    have hι : Cardinal.mk (Basis.ofVectorSpaceIndex ℝ U) = Cardinal.aleph0 := by
      simpa only [Cardinal.lift_id, 𝒰.isUniverse.rank_eq_aleph0] using b.mk_eq_rank
    have : Countable (Basis.ofVectorSpaceIndex ℝ U) := Cardinal.mk_le_aleph0_iff.1 hι.le
    have : Nonempty (Basis.ofVectorSpaceIndex ℝ U) :=
      Cardinal.mk_ne_zero_iff.1 (hι ▸ Cardinal.aleph0_ne_zero)
    obtain ⟨f, hf⟩ := exists_surjective_nat (Basis.ofVectorSpaceIndex ℝ U)
    have hbot : (⊥ : Submodule ℝ U) ∈ 𝒰.indexingSet.carrier :=
      ⟨inferInstance, fun g x hx => by rw [(Submodule.mem_bot ℝ).1 hx, map_zero]; exact zero_mem _⟩
    have step : ∀ (A : 𝒰.indexingSet.carrier) (n : ℕ),
        ∃ B : 𝒰.indexingSet.carrier, A.1 ≤ B.1 ∧ b (f n) ∈ B.1 := fun A n => by
      have := A.2.1
      obtain ⟨V, h₁, h₂, h₃⟩ := 𝒰.exists_invariant_le (A.1 ⊔ ℝ ∙ b (f n)) inferInstance
      exact ⟨⟨V, h₁, h₂⟩, le_sup_left.trans h₃,
        h₃ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))⟩
    choose next hle hmem using step
    let A : ℕ → 𝒰.indexingSet.carrier := fun n => Nat.rec ⟨⊥, hbot⟩ (fun n B => next B n) n
    have hmono : Monotone fun n => (A n).1 := monotone_nat_of_le_succ fun n => hle (A n) n
    refine ⟨⟨fun n => (A n).1, fun n => (A n).2, hmono, rfl, fun u => ?_⟩, fun n => (A _).2⟩
    have hspan : Submodule.span ℝ (Set.range (b ∘ f)) ≤ ⨆ n, (A n).1 :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun n =>
        Submodule.mem_iSup_of_mem (n + 1) (hmem (A n) n))
    rw [hf.range_comp, b.span_eq] at hspan
    exact (Submodule.mem_iSup_of_directed _ hmono.directed_le).1 (hspan Submodule.mem_top)

def restrict (α : H →ₜ* G) : GUniverse H U where
  act := 𝒰.act.comp α.toMonoidHom
  continuous_act u := (𝒰.continuous_act u).comp (map_continuous α)
  isUniverse := 𝒰.isUniverse
  exists_invariant_le W hW :=
    let ⟨V, h₁, h₂, h₃⟩ := 𝒰.exists_invariant_le W hW
    ⟨V, h₁, fun _ => h₂ _, h₃⟩
  exists_fixed := let ⟨u, h₀, h⟩ := 𝒰.exists_fixed; ⟨u, h₀, fun _ => h _⟩
  exists_copy V W hV hW _ := by
    obtain ⟨V', hV', hinv, hle⟩ := 𝒰.exists_invariant_le V hV
    obtain ⟨f, hf, hfW⟩ := 𝒰.exists_copy V' W hV' hW hinv
    exact ⟨f.comp { toLinearMap := Submodule.inclusion hle, norm_map' := fun _ => rfl },
      fun _ v v' hv => hf _ ⟨v, hle v.2⟩ ⟨v', hle v'.2⟩ hv, fun v => hfW _⟩

def IndexingSet.restrict {𝒰 : GUniverse G U} (𝒜 : 𝒰.IndexingSet) (α : H →ₜ* G) :
    (𝒰.restrict α).IndexingSet where
  carrier := 𝒜.carrier
  subset_indexingSet _ hV :=
    ⟨(𝒜.subset_indexingSet hV).1, fun _ => (𝒜.subset_indexingSet hV).2 _⟩
  exists_indexingSequence :=
    let ⟨s, hs⟩ := 𝒜.exists_indexingSequence
    ⟨⟨s.space, fun n => ⟨(s.space_mem n).1, fun _ => (s.space_mem n).2 _⟩,
      s.monotone_space, s.space_zero, s.exists_mem⟩, hs⟩

def isoFamily : Set (ClosedSubgroup G) :=
  {K | ∃ e : U ≃ₗᵢ[ℝ] U', ∀ g ∈ K, ∀ u, e (𝒰.act g u) = 𝒰'.act g (e u)}

def isometryFamily : Set (ClosedSubgroup G) :=
  {K | ∃ f : U →ₗᵢ[ℝ] U', ∀ g ∈ K, ∀ u, f (𝒰.act g u) = 𝒰'.act g (f u)}

end CoordinateFree.GUniverse
