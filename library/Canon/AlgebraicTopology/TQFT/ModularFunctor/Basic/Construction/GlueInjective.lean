import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs
import Mathlib.Order.CompletePartialOrder

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace GlueInjective

variable {A : Type} [AddCommGroup A]

lemma qmap_surjective (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex)
    (Z : ExtendedSurface) (e : Z.carrier ≃ₜ Y.GluedSpace τ) :
    Function.Surjective (qmap Y τ Z e) := fun a => by
  obtain ⟨y, hy⟩ := Quot.exists_rep (e a)
  exact ⟨y, show e.symm (Quot.mk _ y) = a by rw [hy, e.symm_apply_apply]⟩

/-- paths inside a set on which all paths with equal ends are homotopic -/
lemma ev_eq_of_simple {X : Type} [TopologicalSpace X] (ρ : Coc A X) {U : Set X}
    (hU : ∀ (a b : X) (γ δ : Path a b), range γ ⊆ U → range δ ⊆ U → γ.Homotopic δ)
    {z a b : X} (βa : Path z a) (βb : Path z b) (γ : Path a b) (ha : range βa ⊆ U)
    (hb : range βb ⊆ U) (hγ : range γ ⊆ U) : ev ρ βa + ev ρ γ = ev ρ βb := by
  rw [← ev_trans]
  refine ev_homotopic ρ (hU _ _ _ _ ?_ hb)
  rw [Path.trans_range]
  exact union_subset ha hγ

end GlueInjective

namespace GlueInjective
theorem glueInj (A : Type) [AddCommGroup A] (h1 : SurfTop) (h2 : LocSimple) (h3 : SubordEq A) :
    GlueInj A := by
  intro Y τ Z e _ ρ hρ
  obtain ⟨hYc, -, hYl, -, -⟩ := h1 Y
  obtain ⟨-, hZt, -, -, -⟩ := h1 Z
  set q := qmap Y τ Z e with hq
  refine h3 Z.carrier ρ 0 fun z => ?_
  obtain ⟨U, hUo, hzU, hU⟩ := h2 Z z
  set F : Set Y.carrier := q ⁻¹' U
  have hFo : IsOpen F := hUo.preimage q.continuous
  set O : Set Y.carrier := ⋃ y : {y // q y = z}, pathComponentIn F y.1
  have hOo : IsOpen O := isOpen_iUnion fun y => hFo.pathComponentIn y.1
  have hcl : IsClosed (q '' Oᶜ) := q.continuous.isClosedMap _ hOo.isClosed_compl
  set N : Set Z.carrier := (q '' Oᶜ)ᶜ ∩ U
  have hzN : z ∈ N := by
    refine ⟨fun ⟨u, hu, hqu⟩ => hu ?_, hzU⟩
    exact mem_iUnion.2 ⟨⟨u, hqu⟩, mem_pathComponentIn_self (show q u ∈ U from hqu ▸ hzU)⟩
  have key : ∀ a ∈ N, ∃ β : Path z a, range β ⊆ U ∧ ev ρ β = 0 := by
    rintro a ⟨haO, -⟩
    obtain ⟨u, rfl⟩ := qmap_surjective Y τ Z e a
    have huO : u ∈ O := by
      by_contra h
      exact haO ⟨u, h, rfl⟩
    obtain ⟨⟨y, hy⟩, hu⟩ := mem_iUnion.1 huO
    have hj : JoinedIn F y u := hu
    refine ⟨((hj.somePath).map q.continuous).cast hy.symm rfl, ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact hj.somePath_mem t
    · rw [ev_cast, ← ev_pull, hρ]
      rfl
  refine ⟨N, (hcl.isOpen_compl.inter hUo).mem_nhds hzN, fun a b γ hγ => ?_⟩
  have haN : a ∈ N := γ.source ▸ hγ ⟨0, rfl⟩
  have hbN : b ∈ N := γ.target ▸ hγ ⟨1, rfl⟩
  obtain ⟨βa, hβa, hea⟩ := key a haN
  obtain ⟨βb, hβb, heb⟩ := key b hbN
  have := ev_eq_of_simple ρ hU βa βb γ hβa hβb (hγ.trans inter_subset_right)
  rw [hea, heb, zero_add] at this
  rw [this]
  rfl

end GlueInjective

end DijkgraafWitten
