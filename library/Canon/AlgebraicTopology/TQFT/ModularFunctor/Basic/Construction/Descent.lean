import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace Descent

variable {A : Type} [AddCommGroup A]

/-- descent along a closed surjection, given saturated local potentials around every fibre -/
lemma descend {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [LocallyPathConnectedSpace X] (h3 : Integrate A) (h4 : SubordEq A) (q : C(X, Z))
    (hc : IsClosedMap q) (hs : Function.Surjective q) (ρ : Coc A X) (O : Z → Set X)
    (F : Z → X → A) (hO : ∀ z, IsOpen (O z)) (hfib : ∀ z, q ⁻¹' {z} ⊆ O z)
    (hsat : ∀ z u u', u ∈ O z → q u = q u' → u' ∈ O z ∧ F z u = F z u')
    (hpot : ∀ z (a b : X) (γ : Path a b), range γ ⊆ O z → ev ρ γ = F z b - F z a) :
    ∃ ρ' : Coc A Z, pull q ρ' = ρ := by
  set W : Z → Set Z := fun z => (q '' (O z)ᶜ)ᶜ with hW
  set f : Z → Z → A := fun z x => F z (Function.surjInv hs x) with hf
  have memW : ∀ z x, x ∈ W z ↔ ∀ v, q v = x → v ∈ O z := by
    intro z x
    simp only [hW, mem_compl_iff, mem_image, not_exists, not_and]
    constructor
    · intro h v hv
      by_contra hv'
      exact h v hv' hv
    · intro h v hv' hv
      exact hv' (h v hv)
  have qW : ∀ z u, u ∈ O z → q u ∈ W z := fun z u hu =>
    (memW z (q u)).2 fun v hv => (hsat z u v hu hv.symm).1
  have fq : ∀ z u, u ∈ O z → f z (q u) = F z u := fun z u hu =>
    (hsat z u _ hu (Function.surjInv_eq hs (q u)).symm).2.symm
  have hloc : LocPot W f := by
    refine ⟨fun z => (hc _ (hO z).isClosed_compl).isOpen_compl, ?_, ?_⟩
    · exact eq_univ_of_forall fun z => mem_iUnion.2 ⟨z, (memW z z).2 fun v hv => hfib z hv⟩
    · rintro z z' x ⟨hx, hx'⟩
      set D : X → A := fun u => F z u - F z' u with hD
      set d := D (Function.surjInv hs x) with hd
      set V := ⋃₀ {U : Set X | IsOpen U ∧ ∀ u ∈ U, D u = d} with hVdef
      have hV : IsOpen V := isOpen_sUnion fun U hU => hU.1
      have hSV : ∀ v, q v = x → v ∈ V := by
        intro v hv
        have h1 := (memW z x).1 hx v hv
        have h2 := (memW z' x).1 hx' v hv
        have hx0 : q v = q (Function.surjInv hs x) := by rw [hv, Function.surjInv_eq hs x]
        have e1 := (hsat z v _ h1 hx0).2
        have e2 := (hsat z' v _ h2 hx0).2
        refine ⟨pathComponentIn (O z ∩ O z') v,
          ⟨((hO z).inter (hO z')).pathComponentIn v, ?_⟩, mem_pathComponentIn_self ⟨h1, h2⟩⟩
        rintro u ⟨γ, hγ⟩
        have g1 := hpot z v u γ (by rintro _ ⟨t, rfl⟩; exact (hγ t).1)
        have g2 := hpot z' v u γ (by rintro _ ⟨t, rfl⟩; exact (hγ t).2)
        show F z u - F z' u = F z _ - F z' _
        rw [← e1, ← e2, sub_eq_sub_iff_sub_eq_sub, ← g1, ← g2]
      refine ⟨(q '' Vᶜ)ᶜ, (hc _ hV.isClosed_compl).isOpen_compl.mem_nhds ?_, ?_⟩
      · rintro ⟨v, hv, rfl⟩
        exact hv (hSV v rfl)
      · intro y hy
        have hyV : Function.surjInv hs y ∈ V := by
          by_contra hn
          exact hy ⟨_, hn, Function.surjInv_eq hs y⟩
        obtain ⟨U, ⟨-, hU⟩, hmem⟩ := mem_sUnion.1 hyV
        exact hU _ hmem
  obtain ⟨ρ', hρ'⟩ := h3 Z Z W f hloc
  refine ⟨ρ', h4 X _ _ fun y => ⟨O (q y), (hO _).mem_nhds (hfib _ rfl),
    fun a b γ hγ => ?_⟩⟩
  have ha : a ∈ O (q y) := hγ ⟨0, γ.source⟩
  have hb : b ∈ O (q y) := hγ ⟨1, γ.target⟩
  rw [ev_pull, hρ' (q y) (q a) (q b) (γ.map q.continuous) ?_, fq _ _ ha, fq _ _ hb,
    hpot _ _ _ γ hγ]
  rintro _ ⟨t, rfl⟩
  exact qW _ _ (hγ ⟨t, rfl⟩)

end Descent

namespace Descent
theorem glueEx (A) [AddCommGroup A] (h1 : SurfTop) (h2 : SeamPot A) (h3 : Integrate A)
    (h4 : SubordEq A) : GlueEx A := by
  intro Y τ Z e hg ρ hm
  obtain ⟨hYc, -, hYl, -, -⟩ := h1 Y
  obtain ⟨-, hZ2, -, -, -⟩ := h1 Z
  choose O F hO hfib hsat hpot using h2 Y τ Z e hg ρ hm
  have hs : Function.Surjective (qmap Y τ Z e) := by
    intro z
    obtain ⟨u, hu⟩ := Quot.exists_rep (e z)
    refine ⟨u, ?_⟩
    show e.symm (Quot.mk _ u) = z
    rw [hu, Homeomorph.symm_apply_apply]
  exact descend h3 h4 (qmap Y τ Z e) (qmap Y τ Z e).continuous.isClosedMap hs ρ O F hO hfib
    hsat hpot

end Descent

end DijkgraafWitten
