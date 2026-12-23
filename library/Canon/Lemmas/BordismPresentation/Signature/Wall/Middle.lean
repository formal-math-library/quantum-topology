/-
The middle term of the signature of two halves is a Maslov index.
-/
import Canon.LinearAlgebra.MaslovIndex
import Canon.Lemmas.BordismPresentation.Signature.Wall.Carried
import Canon.Lemmas.BordismPresentation.Signature.Wall.Realise
import Canon.Lemmas.BordismPresentation.Signature.Wall.Vanishing
import Canon.Lemmas.Inertia.CommonPullback

/-!
# The middle term

Let a fundamental chain be split over an open cover `A`, `B`, with boundary in `S`, and let an
edge `η : D → S ∩ A ∩ B` carry the cycles of that intersection.  Suppose that three spaces map to
`S ∩ A`, to `S ∩ B` and to `A ∩ B` over the edge and these retract to them over the edge.  Then
the classes exact on both halves correspond to the pairs of the Maslov index of the three images
in `H¹(D)`, with minus the form, so they contribute minus that index.

## Main definitions

* `BordismPresentation.SignatureLayer.cupOn hσ`: the cup product of classes of degree one on a
  cycle.

## Main results

* `BordismPresentation.SignatureLayer.cupOn_eq_zero_of_mem_range`.
* `BordismPresentation.SignatureLayer.sigPos_sub_sigNeg_exactClasses_eq_neg_maslovIndexB`.
-/

open Set Function Module AlgebraicTopology

noncomputable section

namespace BordismPresentation.SignatureLayer

variable {X D C : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace C]

section CupOn

variable {σ : singularChain D (1 + 1)}

/-- The cup product of two classes of degree one evaluated on a cycle of degree two. -/
def cupOn (hσ : singularChainBoundary D (1 + 1) σ = 0) :
    LinearMap.BilinForm ℝ (singularCohomologyB ℝ D ℝ 1) :=
  (((cochainCupAux (LinearMap.mul ℝ ℝ) 1 1 (1 + 1)).compr₂
      (Manifold.IntersectionForm.chainEval σ)).domRestrict₁₂
    (singularCocyclesB ℝ D ℝ 1) (singularCocyclesB ℝ D ℝ 1)).liftQ₂ _ _
    (fun φ hφ => LinearMap.mem_ker.2 (LinearMap.ext fun ψ => by
      obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1 hφ
      show Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℝ ℝ) 1 1 (1 + 1) φ.1 ψ.1) σ = 0
      have h := linearCombination_cochainCupAux_boundary (R := ℝ) (LinearMap.mul ℝ ℝ)
        (show (1 + 1 : ℕ) = 0 + 1 + 1 from rfl) η ψ.1 σ
      rw [hσ, map_zero, show singularCoboundary ℝ D ℝ 1 ψ.1 = 0 from
        mem_singularCocycles_iff.1 ψ.2, map_zero, linearCombination_zero_cochain, smul_zero,
        add_zero] at h
      rw [← show singularCoboundary ℝ D ℝ 0 η = φ.1 from hη]
      exact h.symm))
    (fun ψ hψ => LinearMap.mem_ker.2 (LinearMap.ext fun φ => by
      obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1 hψ
      show Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℝ ℝ) 1 1 (1 + 1) φ.1 ψ.1) σ = 0
      have h := linearCombination_cochainCupAux_boundary (R := ℝ) (LinearMap.mul ℝ ℝ)
        (show (1 + 1 : ℕ) = 1 + 0 + 1 from rfl) φ.1 η σ
      rw [hσ, map_zero, show singularCoboundary ℝ D ℝ 1 φ.1 = 0 from
        mem_singularCocycles_iff.1 φ.2, map_zero, LinearMap.zero_apply,
        linearCombination_zero_cochain, zero_add, pow_one, neg_smul, one_zsmul] at h
      rw [← show singularCoboundary ℝ D ℝ 0 η = ψ.1 from hη]
      exact neg_eq_zero.1 h.symm))

/-- The value of the cup product on two classes. -/
theorem cupOn_mk (hσ : singularChainBoundary D (1 + 1) σ = 0)
    (φ ψ : singularCocyclesB ℝ D ℝ 1) :
    cupOn hσ (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) 1 1 (1 + 1) φ.1 ψ.1) σ :=
  rfl

end CupOn

section Carried

/-- The pull-back of a cochain which is closed on a set along a map into it is a cocycle. -/
theorem singularCochainMap_mem_cocycles {T : Set X} (f : C(D, X)) (hf : ∀ y, f y ∈ T)
    {θ : singularCochain X ℝ 1} (hθ : θ ∈ closedCochains T) :
    singularCochainMap ℝ ℝ 1 f θ ∈ singularCocyclesB ℝ D ℝ 1 := by
  refine mem_singularCocycles_iff.2 ?_
  rw [← singularCochainMap_singularCoboundary]
  exact isVanishingOn_univ_iff.1
    ((IsVanishingOn.singularCochainMap ℝ f (S := T) hθ).mono fun y _ => hf y)

/-- The class on the edge of a cochain which is closed on a set containing it. -/
def edgeClass (η : C(D, X)) {T : Set X} (hη : ∀ y, η y ∈ T) :
    closedCochains T →ₗ[ℝ] singularCohomologyB ℝ D ℝ 1 :=
  (Submodule.mkQ _).comp (((singularCochainMap ℝ ℝ 1 η).comp (closedCochains T).subtype).codRestrict
    _ fun θ => singularCochainMap_mem_cocycles η hη θ.2)

/-- The class on the edge is the class of the pull-back. -/
theorem edgeClass_apply (η : C(D, X)) {T : Set X} (hη : ∀ y, η y ∈ T) (θ : closedCochains T) :
    edgeClass η hη θ = Submodule.Quotient.mk
      ⟨singularCochainMap ℝ ℝ 1 η θ.1, singularCochainMap_mem_cocycles η hη θ.2⟩ :=
  rfl

/-- Cochains with the same pull-back to the edge have the same class there. -/
theorem edgeClass_congr {η : C(D, X)} {T T' : Set X} {hη : ∀ y, η y ∈ T} {hη' : ∀ y, η y ∈ T'}
    {θ : closedCochains T} {ω : closedCochains T'}
    (h : singularCochainMap ℝ ℝ 1 η θ.1 = singularCochainMap ℝ ℝ 1 η ω.1) :
    edgeClass η hη θ = edgeClass η hη' ω := by
  rw [edgeClass_apply, edgeClass_apply]
  congr 2

/-- The class on the edge of a difference is the difference of the classes. -/
theorem edgeClass_sub {η : C(D, X)} {T T' T'' : Set X} {hη : ∀ y, η y ∈ T}
    {hη' : ∀ y, η y ∈ T'} {hη'' : ∀ y, η y ∈ T''}
    {θ : closedCochains T} {ω : closedCochains T'} {κ : closedCochains T''}
    (h : κ.1 = θ.1 - ω.1) :
    edgeClass η hη θ - edgeClass η hη' ω = edgeClass η hη'' κ := by
  rw [edgeClass_apply, edgeClass_apply, edgeClass_apply, ← singularCohomologyB.mk_sub]
  refine congrArg _ (Subtype.ext ?_)
  show singularCochainMap ℝ ℝ 1 η θ.1 - singularCochainMap ℝ ℝ 1 η ω.1 =
    singularCochainMap ℝ ℝ 1 η κ.1
  rw [h, map_sub]

/-- The cup product of two cochains closed on a set is closed on it. -/
theorem isVanishingOn_singularCoboundary_cup {T : Set X} (θ ω : closedCochains T) :
    IsVanishingOn (singularCoboundary ℝ X ℝ (1 + 1)
      (cochainCupAux (LinearMap.mul ℝ ℝ) 1 1 (1 + 1) θ.1 ω.1)) T := by
  rw [singularCoboundary_cochainCupAux (LinearMap.mul ℝ ℝ) 1 1, pow_one, neg_smul, one_smul,
    ← sub_eq_add_neg]
  exact (IsVanishingOn.cochainCupAux_left (φ := singularCoboundary ℝ X ℝ 1 θ.1) (S := T)
    (LinearMap.mul ℝ ℝ) 1 _ ω.1 θ.2).sub (IsVanishingOn.cochainCupAux_right
      (φ := singularCoboundary ℝ X ℝ 1 ω.1) (S := T) (LinearMap.mul ℝ ℝ) 1 _ θ.1 ω.2)

variable {T : Set X} {η : C(D, X)} {k : C(D, C)}

/-- A cochain closed on the set restricts to the edge as a class of the space. -/
theorem IsCarriedBy.edgeClass_mem_range (h : IsCarriedBy T η k) (θ : closedCochains T) :
    edgeClass η h.mem θ ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 k) := by
  obtain ⟨m, hm, he⟩ := h.1
  refine ⟨Submodule.Quotient.mk ⟨_, singularCochainMap_mem_cocycles m hm θ.2⟩, ?_⟩
  rw [singularCohomologyB.map_mk]
  refine congrArg _ (Subtype.ext ?_)
  show singularCochainMap ℝ ℝ 1 k (singularCochainMap ℝ ℝ 1 m θ.1) = singularCochainMap ℝ ℝ 1 η θ.1
  rw [← LinearMap.comp_apply, ← singularCochainMap_comp, he]

/-- A class of the space restricted to the edge is that of a cochain closed on the set. -/
theorem IsCarriedBy.exists_edgeClass_eq (h : IsCarriedBy T η k)
    {u : singularCohomologyB ℝ D ℝ 1}
    (hu : u ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 k)) :
    ∃ θ : closedCochains T, edgeClass η h.mem θ = u := by
  obtain ⟨c, rfl⟩ := hu
  obtain ⟨x, rfl⟩ := singularCohomologyB.exists_mk_eq c
  obtain ⟨θ, hθ, hθx⟩ := h.exists_mem_closedCochains (mem_singularCocycles_iff.1 x.2)
  refine ⟨⟨θ, hθ⟩, ?_⟩
  rw [singularCohomologyB.map_mk, edgeClass_apply]
  exact congrArg (fun w => (Submodule.Quotient.mk w : singularCohomologyB ℝ D ℝ 1))
    (Subtype.ext hθx)

end Carried

section Middle

variable {CA CB F : Type} [TopologicalSpace CA] [TopologicalSpace CB] [TopologicalSpace F]
  {S A B : Set X} {η : C(D, X)} {kA : C(D, CA)} {kB : C(D, CB)} {i : C(D, F)}
  {z a b : singularChain X (1 + 1 + (1 + 1))} {s c : singularChain X (1 + 1 + (1 + 1) - 1)}
  {σ : singularChain D (1 + 1)}

/-- The values of products of closed cochains on the crease are those on the edge. -/
theorem linearCombination_cup_eq_cupOn (hcA : IsCarriedBy (S ∩ A) η kA)
    (hcF : IsCarriedBy (A ∩ B) η i) (hσ0 : singularChainBoundary D (1 + 1) σ = 0)
    (hσ : ∀ Φ : singularCochain X ℝ (1 + 1),
      IsVanishingOn (singularCoboundary ℝ X ℝ (1 + 1) Φ) (S ∩ A ∩ B) →
        Finsupp.linearCombination ℤ Φ (singularChainBoundary X (1 + 1 + (1 + 1) - 1) c) =
          Finsupp.linearCombination ℤ Φ (singularChainPush (1 + 1) η σ))
    (θ ω : closedCochains (S ∩ A ∩ B)) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) 1 1 (1 + 1) θ.1 ω.1)
        (singularChainBoundary X (1 + 1 + (1 + 1) - 1) c) =
      cupOn hσ0
        (edgeClass η (T := S ∩ A ∩ B) (fun y => ⟨hcA.mem y, (hcF.mem y).2⟩) θ)
        (edgeClass η (T := S ∩ A ∩ B) (fun y => ⟨hcA.mem y, (hcF.mem y).2⟩) ω) := by
  refine ((hσ _ (isVanishingOn_singularCoboundary_cup θ ω)).trans
    (linearCombination_singularCochainMap_eq (R := ℝ) (1 + 1) η _ σ).symm).trans ?_
  refine Eq.trans ?_ (cupOn_mk hσ0 _ _).symm
  exact congrArg (fun Φ => Finsupp.linearCombination ℤ Φ σ)
    (singularCochainMap_cochainCupAux (R := ℝ) (LinearMap.mul ℝ ℝ) 1 1 (1 + 1) η θ.1 ω.1)

variable (hz : singularChainBoundary X (1 + 1 + (1 + 1)) z ∈
  singularChainsIn X S (1 + 1 + (1 + 1) - 1))
  (hs : s ∈ singularChainsIn X (S ∩ A) (1 + 1 + (1 + 1) - 1))
  (hc : c ∈ singularChainsIn X (A ∩ B) (1 + 1 + (1 + 1) - 1))
  (hsc : singularChainBoundary X (1 + 1 + (1 + 1)) a = s + c)

include hz hs hc hsc

/-- **The cup product vanishes on the image of each of the three spaces.** -/
theorem cupOn_eq_zero_of_mem_range (hab : z = a + b)
    (hb : b ∈ singularChainsIn X B (1 + 1 + (1 + 1)))
    (hcA : IsCarriedBy (S ∩ A) η kA) (hcB : IsCarriedBy (S ∩ B) η kB)
    (hcF : IsCarriedBy (A ∩ B) η i) (hσ0 : singularChainBoundary D (1 + 1) σ = 0)
    (hσ : ∀ Φ : singularCochain X ℝ (1 + 1),
      IsVanishingOn (singularCoboundary ℝ X ℝ (1 + 1) Φ) (S ∩ A ∩ B) →
        Finsupp.linearCombination ℤ Φ (singularChainBoundary X (1 + 1 + (1 + 1) - 1) c) =
          Finsupp.linearCombination ℤ Φ (singularChainPush (1 + 1) η σ))
    {L : Submodule ℝ (singularCohomologyB ℝ D ℝ 1)}
    (hL : L = LinearMap.range (singularCohomologyB.map ℝ ℝ 1 kA) ∨
      L = LinearMap.range (singularCohomologyB.map ℝ ℝ 1 kB) ∨
      L = LinearMap.range (singularCohomologyB.map ℝ ℝ 1 i)) :
    ∀ u ∈ L, ∀ v ∈ L, cupOn hσ0 u v = 0 := by
  have key : ∀ {T : Set X} {C : Type} [TopologicalSpace C] {k : C(D, C)}
      (hk : IsCarriedBy T η k) (hT : S ∩ A ∩ B ⊆ T) (d : singularChain X (1 + 1 + (1 + 1) - 1)),
      d ∈ singularChainsIn X T (1 + 1 + (1 + 1) - 1) →
      (singularChainBoundary X (1 + 1 + (1 + 1) - 1) c =
          singularChainBoundary X (1 + 1 + (1 + 1) - 1) d ∨
        singularChainBoundary X (1 + 1 + (1 + 1) - 1) c =
          -singularChainBoundary X (1 + 1 + (1 + 1) - 1) d) →
      ∀ u ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 k),
        ∀ v ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 k), cupOn hσ0 u v = 0 := by
    intro T C _ k hk hT d hd hcd u hu v hv
    obtain ⟨θ, rfl⟩ := hk.exists_edgeClass_eq hu
    obtain ⟨ω, rfl⟩ := hk.exists_edgeClass_eq hv
    refine (linearCombination_cup_eq_cupOn hcA hcF hσ0 hσ ⟨θ.1, IsVanishingOn.mono θ.2 hT⟩
      ⟨ω.1, IsVanishingOn.mono ω.2 hT⟩).symm.trans ?_
    have h0 : Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℝ ℝ) 1 1 (1 + 1) θ.1 ω.1)
        (singularChainBoundary X (1 + 1 + (1 + 1) - 1) d) = 0 := by
      rw [linearCombination_cochainCupAux_boundary (R := ℝ) (LinearMap.mul ℝ ℝ)
          (show (1 + 1 + (1 + 1) - 1 : ℕ) = 1 + 1 + 1 from rfl) θ.1 ω.1 d,
        (IsVanishingOn.cochainCupAux_left (S := T) (LinearMap.mul ℝ ℝ) 1 _ ω.1
          θ.2).linearCombination_eq_zero hd,
        (IsVanishingOn.cochainCupAux_right (S := T) (LinearMap.mul ℝ ℝ) 1 _ θ.1
          ω.2).linearCombination_eq_zero hd, smul_zero, add_zero]
    rcases hcd with e | e
    · rw [e]; exact h0
    · rw [e, map_neg, neg_eq_zero]; exact h0
  have hdd := singularChainBoundary_pred_singularChainBoundary (X := X) (1 + 1 + (1 + 1))
  rcases hL with rfl | rfl | rfl
  · refine key hcA inter_subset_left s hs (Or.inr ?_)
    have h := congrArg (singularChainBoundary X (1 + 1 + (1 + 1) - 1)) hsc
    rw [hdd, map_add] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  · refine key hcB (fun y hy => ⟨hy.1.1, hy.2⟩)
      (singularChainBoundary X (1 + 1 + (1 + 1)) z - s) ?_ (Or.inl ?_)
    · refine mem_singularChainsIn_inter
        (Submodule.sub_mem _ hz (singularChainsIn_mono inter_subset_left _ hs)) ?_
      rw [show singularChainBoundary X (1 + 1 + (1 + 1)) z - s =
        singularChainBoundary X (1 + 1 + (1 + 1)) b + c by rw [hab, map_add, hsc]; abel]
      exact Submodule.add_mem _ (singularChainBoundary_mem_singularChainsIn hb)
        (singularChainsIn_mono inter_subset_right _ hc)
    · have h := congrArg (singularChainBoundary X (1 + 1 + (1 + 1) - 1)) hsc
      rw [hdd, map_add] at h
      rw [map_sub, hdd, zero_sub]
      exact eq_neg_of_add_eq_zero_right h.symm
  · exact key hcF (fun y hy => ⟨hy.1.2, hy.2⟩) c hc (Or.inl rfl)

/-- **The classes exact on both halves contribute minus the Maslov index** of the images of the
three spaces in the cohomology of the edge. -/
theorem sigPos_sub_sigNeg_exactClasses_eq_neg_maslovIndexB (hA : IsOpen A) (hB : IsOpen B)
    (hAB : A ∪ B = univ) (hab : z = a + b)
    (ha : a ∈ singularChainsIn X A (1 + 1 + (1 + 1)))
    (hb : b ∈ singularChainsIn X B (1 + 1 + (1 + 1)))
    (hcA : IsCarriedBy (S ∩ A) η kA) (hcB : IsCarriedBy (S ∩ B) η kB)
    (hcF : IsCarriedBy (A ∩ B) η i)
    (hret : ∀ d ∈ singularChainsIn X (S ∩ A ∩ B) 1, singularChainBoundary X 1 d = 0 →
      ∃ d' : singularChain D 1, singularChainBoundary D 1 d' = 0 ∧
        ∀ θ ∈ closedCochains (S ∩ A ∩ B), Finsupp.linearCombination ℤ θ d =
          Finsupp.linearCombination ℤ θ (singularChainPush 1 η d'))
    (hσ0 : singularChainBoundary D (1 + 1) σ = 0)
    (hσ : ∀ Φ : singularCochain X ℝ (1 + 1),
      IsVanishingOn (singularCoboundary ℝ X ℝ (1 + 1) Φ) (S ∩ A ∩ B) →
        Finsupp.linearCombination ℤ Φ (singularChainBoundary X (1 + 1 + (1 + 1) - 1) c) =
          Finsupp.linearCombination ℤ Φ (singularChainPush (1 + 1) η σ))
    [FiniteDimensional ℝ (relativeCohomology ℝ X ℝ S (1 + 1))]
    [FiniteDimensional ℝ (singularCohomologyB ℝ D ℝ 1)] :
    (sigPos ((cupForm hz).toQuadraticMap.restrict
        (exactClasses S A 1 ⊓ exactClasses S B 1)) : ℤ) -
      sigNeg ((cupForm hz).toQuadraticMap.restrict (exactClasses S A 1 ⊓ exactClasses S B 1)) =
    -(cupOn hσ0).maslovIndexB (LinearMap.range (singularCohomologyB.map ℝ ℝ 1 kA))
      (LinearMap.range (singularCohomologyB.map ℝ ℝ 1 kB))
      (LinearMap.range (singularCohomologyB.map ℝ ℝ 1 i)) := by
  set LA := LinearMap.range (singularCohomologyB.map ℝ ℝ 1 kA)
  set LB := LinearMap.range (singularCohomologyB.map ℝ ℝ 1 kB)
  set LF := LinearMap.range (singularCohomologyB.map ℝ ℝ 1 i)
  have hηT : ∀ y, η y ∈ S ∩ A ∩ B := fun y => ⟨hcA.mem y, (hcF.mem y).2⟩
  have hTB : S ∩ A ∩ B ⊆ S ∩ B := fun y hy => ⟨hy.1.1, hy.2⟩
  have hTF : S ∩ A ∩ B ⊆ A ∩ B := fun y hy => ⟨hy.1.2, hy.2⟩
  -- the local primitives
  let M : Submodule ℝ (relativeCocycles ℝ X ℝ S (1 + 1) × singularCochain X ℝ 1 ×
      singularCochain X ℝ 1) :=
    { carrier := {p | IsVanishingOn (p.1.1 - singularCoboundary ℝ X ℝ 1 p.2.1) A ∧
        IsVanishingOn (p.1.1 - singularCoboundary ℝ X ℝ 1 p.2.2) B}
      add_mem' := fun {p q} hp hq => by
        constructor
        · rw [Prod.fst_add, Prod.snd_add, Prod.fst_add, Submodule.coe_add, map_add,
            add_sub_add_comm]
          exact hp.1.add hq.1
        · rw [Prod.fst_add, Prod.snd_add, Prod.snd_add, Submodule.coe_add, map_add,
            add_sub_add_comm]
          exact hp.2.add hq.2
      zero_mem' := by constructor <;> simpa using isVanishingOn_zero (A := ℝ) (1 + 1) _
      smul_mem' := fun r p hp => by
        constructor
        · rw [Prod.smul_fst, Prod.smul_snd, Prod.smul_fst, Submodule.coe_smul, map_smul,
            ← smul_sub]
          exact hp.1.smul r
        · rw [Prod.smul_fst, Prod.smul_snd, Prod.smul_snd, Submodule.coe_smul, map_smul,
            ← smul_sub]
          exact hp.2.smul r }
  have hclosed : ∀ (φ : relativeCocycles ℝ X ℝ S (1 + 1)) (T : Set X) (θ : singularCochain X ℝ 1),
      IsVanishingOn (φ.1 - singularCoboundary ℝ X ℝ 1 θ) T → θ ∈ closedCochains (S ∩ T) :=
    fun φ T θ hθ => by
      show IsVanishingOn (singularCoboundary ℝ X ℝ 1 θ) (S ∩ T)
      rw [show singularCoboundary ℝ X ℝ 1 θ = φ.1 - (φ.1 - singularCoboundary ℝ X ℝ 1 θ) by abel]
      exact (IsVanishingOn.mono (mem_relativeCochains_iff_forall.1 φ.2.1) inter_subset_left).sub
        (hθ.mono inter_subset_right)
  let toD : M →ₗ[ℝ] ↥(exactClasses S A 1 ⊓ exactClasses S B 1) :=
    (((Submodule.mkQ _).comp (LinearMap.fst ℝ _ _)).comp M.subtype).codRestrict _ fun p =>
      ⟨mem_exactClasses_iff.2 ⟨_, p.2.1⟩, mem_exactClasses_iff.2 ⟨_, p.2.2⟩⟩
  let cA : M →ₗ[ℝ] closedCochains (S ∩ A) :=
    (((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _)).comp M.subtype).codRestrict _
      fun p => hclosed p.1.1 A _ p.2.1
  let cB : M →ₗ[ℝ] closedCochains (S ∩ B) :=
    (((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)).comp M.subtype).codRestrict _
      fun p => hclosed p.1.1 B _ p.2.2
  have hγ : ∀ p : M, (cA p).1 - (cB p).1 ∈ closedCochains (A ∩ B) := fun p => by
    show IsVanishingOn (singularCoboundary ℝ X ℝ 1 (p.1.2.1 - p.1.2.2)) (A ∩ B)
    rw [show singularCoboundary ℝ X ℝ 1 (p.1.2.1 - p.1.2.2) =
      (p.1.1.1 - singularCoboundary ℝ X ℝ 1 p.1.2.2) -
        (p.1.1.1 - singularCoboundary ℝ X ℝ 1 p.1.2.1) by rw [map_sub]; abel]
    exact (p.2.2.mono inter_subset_right).sub (p.2.1.mono inter_subset_left)
  let x₁ := (edgeClass η hcA.mem).comp cA
  let x₂ := -((edgeClass η hcB.mem).comp cB)
  have hsum : ∀ p : M, x₁ p + x₂ p = edgeClass η hcF.mem ⟨_, hγ p⟩ := fun p => by
    show edgeClass η hcA.mem (cA p) + -edgeClass η hcB.mem (cB p) = _
    rw [← sub_eq_add_neg]
    exact edgeClass_sub rfl
  let toM : M →ₗ[ℝ] ↥(LinearMap.BilinForm.maslovDomain LA LB LF) :=
    (x₁.prod x₂).codRestrict _ fun p =>
      ⟨⟨hcA.edgeClass_mem_range _, Submodule.neg_mem _ (hcB.edgeClass_mem_range _)⟩, by
        show x₁ p + x₂ p ∈ LF
        rw [show x₁ p + x₂ p = edgeClass η hcF.mem ⟨_, hγ p⟩ from hsum p]
        exact hcF.edgeClass_mem_range _⟩
  have htoD : Surjective toD := by
    rintro ⟨x, hxA, hxB⟩
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨α, hα⟩ := mem_exactClasses_iff.1 hxA
    obtain ⟨β, hβ⟩ := mem_exactClasses_iff.1 hxB
    exact ⟨⟨(φ, α, β), hα, hβ⟩, rfl⟩
  have htoM : Surjective toM := by
    rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, huv⟩
    obtain ⟨θ, hθ⟩ := hcA.exists_edgeClass_eq hu
    obtain ⟨ω, hω⟩ := hcB.exists_edgeClass_eq (Submodule.neg_mem _ hv)
    obtain ⟨γ, hγ'⟩ := hcF.exists_edgeClass_eq (u := u + v) huv
    have hper : ∀ d ∈ singularChainsIn X (S ∩ A ∩ B) 1, singularChainBoundary X 1 d = 0 →
        Finsupp.linearCombination ℤ (θ.1 - ω.1 - γ.1) d = 0 := by
      intro d hd hd0
      obtain ⟨d', hd'0, hd'⟩ := hret d hd hd0
      let cT : closedCochains (S ∩ A ∩ B) :=
        ⟨θ.1 - ω.1 - γ.1, Submodule.sub_mem _ (Submodule.sub_mem _
          (IsVanishingOn.mono θ.2 inter_subset_left) (IsVanishingOn.mono ω.2 hTB))
          (IsVanishingOn.mono γ.2 hTF)⟩
      have h0 : edgeClass η hηT cT = 0 := by
        rw [← edgeClass_sub (θ := (⟨θ.1 - ω.1, Submodule.sub_mem _
            (IsVanishingOn.mono θ.2 inter_subset_left) (IsVanishingOn.mono ω.2 hTB)⟩ :
              closedCochains (S ∩ A ∩ B))) (ω := γ) (κ := cT) (hη := hηT) (hη' := hcF.mem) rfl,
          ← edgeClass_sub (θ := θ) (ω := ω) (hη := hcA.mem) (hη' := hcB.mem) rfl, hθ, hω, hγ']
        abel
      obtain ⟨ξ, hξ⟩ := mem_singularCoboundaries_succ_iff.1
        (singularCohomologyB.mk_eq_zero_iff.1 h0)
      rw [hd' _ cT.2, ← linearCombination_singularCochainMap_eq (R := ℝ),
        show singularCochainMap ℝ ℝ 1 η cT.1 = singularCoboundary ℝ D ℝ 0 ξ from hξ.symm,
        linearCombination_singularCoboundary_eq (R := ℝ), hd'0, map_zero]
    obtain ⟨φ, α, β, hα, hβ, hαθ, hβω⟩ :=
      exists_mk_mem_exactClasses hA hB hAB θ.2 ω.2 γ.2 hper
    refine ⟨⟨(φ, α, β), hα, hβ⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · show edgeClass η hcA.mem (cA _) = u
      refine Eq.trans (edgeClass_congr ?_) hθ
      show singularCochainMap ℝ ℝ 1 η α = singularCochainMap ℝ ℝ 1 η θ.1
      rw [← sub_eq_zero, ← map_sub]
      exact isVanishingOn_univ_iff.1 ((hαθ.singularCochainMap ℝ η).mono fun y _ => hcA.mem y)
    · show -edgeClass η hcB.mem (cB _) = v
      rw [← neg_neg v, neg_inj]
      refine Eq.trans (edgeClass_congr ?_) hω
      show singularCochainMap ℝ ℝ 1 η β = singularCochainMap ℝ ℝ 1 η ω.1
      rw [← sub_eq_zero, ← map_sub]
      exact isVanishingOn_univ_iff.1 ((hβω.singularCochainMap ℝ η).mono fun y _ => hcB.mem y)
  have key : ((cupForm hz).toQuadraticMap.restrict
      (exactClasses S A 1 ⊓ exactClasses S B 1)).comp toD =
        (-LinearMap.BilinForm.maslovForm (cupOn hσ0) LA LB LF).comp toM := by
    ext p
    show cupForm hz (Submodule.Quotient.mk p.1.1) (Submodule.Quotient.mk p.1.1) =
      -cupOn hσ0 (x₂ p) (x₁ p + x₂ p)
    rw [cupForm_self_eq_neg hz hab ha hb hs hc hsc p.2.1 p.2.2]
    have hV : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) 1 1 (1 + 1)
          (p.1.2.1 - p.1.2.2) p.1.2.1) (singularChainBoundary X (1 + 1 + (1 + 1) - 1) c) =
        cupOn hσ0 (x₁ p + x₂ p) (x₁ p) := by
      refine (linearCombination_cup_eq_cupOn hcA hcF hσ0 hσ
        ⟨_, IsVanishingOn.mono (hγ p) hTF⟩
        ⟨_, IsVanishingOn.mono (cA p).2 inter_subset_left⟩).trans ?_
      rw [hsum]
      exact congrArg₂ (fun u v => cupOn hσ0 u v) (edgeClass_congr (hη' := hcF.mem) rfl)
          (edgeClass_congr (hη' := hcA.mem) rfl)
    have hI := fun {L} hL => cupOn_eq_zero_of_mem_range hz hs hc hsc hab hb hcA hcB hcF hσ0 hσ
      (L := L) hL
    refine (congrArg Neg.neg hV).trans (congrArg Neg.neg ?_)
    have h₁ := hI (Or.inl rfl) _ (hcA.edgeClass_mem_range (cA p)) _
      (hcA.edgeClass_mem_range (cA p))
    have h₂ := hI (Or.inr (Or.inl rfl)) _ (hcB.edgeClass_mem_range (cB p)) _
      (hcB.edgeClass_mem_range (cB p))
    simp only [x₁, x₂, LinearMap.neg_apply, LinearMap.comp_apply, map_add, map_neg,
      LinearMap.add_apply, h₁, h₂]
    ring
  rw [QuadraticForm.sigPos_eq_of_comp_eq (M := M) (p₁ := toD) (p₂ := toM)
      (q₂ := -LinearMap.BilinForm.maslovForm (cupOn hσ0) LA LB LF) htoD htoM key,
    QuadraticForm.sigNeg_eq_of_comp_eq (M := M) (p₁ := toD) (p₂ := toM)
      (q₂ := -LinearMap.BilinForm.maslovForm (cupOn hσ0) LA LB LF) htoD htoM key,
    sigPos_neg, sigNeg_neg, LinearMap.BilinForm.maslovIndexB, neg_sub]

end Middle

end BordismPresentation.SignatureLayer
