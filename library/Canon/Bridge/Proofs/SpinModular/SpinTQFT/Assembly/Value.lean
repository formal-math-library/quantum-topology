/-
The values of closed morphisms of the category of spin surfaces.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Category
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Closed
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyKappa
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaValue

/-!
# The value of a closed morphism

The value of an endomorphism of the empty spin surface is the spin theta of a bordism that
represents it times two to the number of components of the bordism.  It is one on the identity and
multiplicative, and twice the spin theta where the bordism is connected.

## Main definitions

* `BordismB.ExtendedSpinSurface.tau`

## Main results

* `Canon.SpinLinkedBordism.IsSpinThetaValue.comp`
* `BordismB.ExtendedSpinSurface.tau_homMk`, `tau_id`, `tau_comp`
-/

noncomputable section

open Set Function CategoryTheory MonoidalCategory Polynomial
open scoped Manifold ContDiff

namespace Canon

open _root_.Canon.SpinModular (IsSpinRoot IsStructureClass IsSpinPairValue OffClass)

namespace LinkedBordism.ClosedPieces

variable {S T U : ExtendedSurface} {M : LinkedBordism S T} {N : LinkedBordism T U}
  [IsEmpty T.surface.carrier]

/-- The pieces of two bordisms, in the composite along a surface without points. -/
def comp (D : M.ClosedPieces) (E : N.ClosedPieces) : (M.comp N).ClosedPieces where
  n := D.n + E.n
  piece k := Sum.elim D.piece E.piece (finSumFinEquiv.symm k)
  map k := Sum.rec (motive := fun k => (Sum.elim D.piece E.piece k).carrier →
      (M.comp N).bordism.carrier)
    (fun k => (M.bordism.gluing N.bordism).inl ∘ D.map k)
    (fun k => (M.bordism.gluing N.bordism).inr ∘ E.map k) (finSumFinEquiv.symm k)
  link k := Sum.rec (motive := fun k => FramedLink (𝓡 3) (Sum.elim D.piece E.piece k).carrier)
    D.link E.link (finSumFinEquiv.symm k)
  isEmbedding k := by
    let G := M.bordism.gluing N.bordism
    have h₁ : ∀ q, q ∈ G.away₁ := fun q ⟨s, _⟩ => isEmptyElim s
    have h₂ : ∀ q, q ∈ G.away₂ := fun q ⟨s, _⟩ => isEmptyElim s
    have c₁ := M.bordism.isOrientationPreserving_gluing₁ N.bordism
    have c₂ := M.bordism.isOrientationReversing_gluing₂ N.bordism
    generalize finSumFinEquiv.symm k = k
    rcases k with k | k
    · obtain ⟨hc, hinj, hd, ho⟩ := D.isEmbedding k
      exact ⟨hc, G.inl_injective.comp hinj,
        fun q => (hd q).comp _ _ (G.isLocalDiffeomorphAt_inl (h₁ _)), fun q =>
          (G.preservesOrientationAt_inl (hc₁ := c₁) (hc₂ := c₂) (h₁ _)).comp (ho q)
            ((G.isLocalDiffeomorphAt_inl (h₁ _)).mdifferentiableAt (by simp))
            (hd.mdifferentiable (by simp) _)⟩
    · obtain ⟨hc, hinj, hd, ho⟩ := E.isEmbedding k
      exact ⟨hc, G.inr_injective.comp hinj,
        fun q => (hd q).comp _ _ (G.isLocalDiffeomorphAt_inr (h₂ _)), fun q =>
          (G.preservesOrientationAt_inr (hc₁ := c₁) (hc₂ := c₂) (h₂ _)).comp (ho q)
            ((G.isLocalDiffeomorphAt_inr (h₂ _)).mdifferentiableAt (by simp))
            (hd.mdifferentiable (by simp) _)⟩
  disjoint k l hkl := by
    let G := M.bordism.gluing N.bordism
    have hij : Disjoint (range G.inl) (range G.inr) :=
      disjoint_left.2 fun _ ⟨q, hq⟩ ⟨r, hr⟩ =>
        G.inl_ne_inr (fun ⟨s, _⟩ => isEmptyElim s) (hq.trans hr.symm)
    have hne := finSumFinEquiv.symm.injective.ne hkl
    show Disjoint (range _) (range _)
    generalize finSumFinEquiv.symm k = k', finSumFinEquiv.symm l = l' at hne
    rcases k' with k | k <;> rcases l' with l | l
    · show Disjoint (range (G.inl ∘ D.map k)) (range (G.inl ∘ D.map l))
      rw [range_comp, range_comp]
      exact (disjoint_image_iff G.inl_injective).2 (D.disjoint fun h => hne (congrArg _ h))
    · exact hij.mono (range_comp_subset_range _ G.inl) (range_comp_subset_range _ G.inr)
    · exact (hij.mono (range_comp_subset_range _ G.inl) (range_comp_subset_range _ G.inr)).symm
    · show Disjoint (range (G.inr ∘ E.map k)) (range (G.inr ∘ E.map l))
      rw [range_comp, range_comp]
      exact (disjoint_image_iff G.inr_injective).2 (E.disjoint fun h => hne (congrArg _ h))
  cover := eq_univ_of_forall fun z => by
    obtain ⟨q, rfl⟩ | ⟨q, rfl⟩ := (M.bordism.gluing N.bordism).exists_inl_or_inr z
    · obtain ⟨l, a, rfl⟩ := mem_iUnion.1 (D.cover.ge (mem_univ q))
      refine mem_iUnion.2 ⟨finSumFinEquiv (.inl l), ?_⟩
      rw [Equiv.symm_apply_apply]
      exact ⟨a, rfl⟩
    · obtain ⟨l, a, rfl⟩ := mem_iUnion.1 (E.cover.ge (mem_univ q))
      refine mem_iUnion.2 ⟨finSumFinEquiv (.inr l), ?_⟩
      rw [Equiv.symm_apply_apply]
      exact ⟨a, rfl⟩
  support_link k := by
    let G := M.bordism.gluing N.bordism
    let inl : M.bordism.carrier → (M.comp N).bordism.carrier := G.inl
    let inr : N.bordism.carrier → (M.comp N).bordism.carrier := G.inr
    have hl : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ inl :=
      fun q => G.isLocalDiffeomorphAt_inl fun ⟨s, _⟩ => isEmptyElim s
    have hr : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ inr :=
      fun q => G.isLocalDiffeomorphAt_inr fun ⟨s, _⟩ => isEmptyElim s
    have hne : ∀ q r, inl q ≠ inr r := fun q r =>
      G.inl_ne_inr fun ⟨s, _⟩ => isEmptyElim s
    rw [support_comp]
    generalize finSumFinEquiv.symm k = k
    rcases k with k | k
    · show (D.link k).support = _
      rw [D.support_link k]
      ext q
      show tangentMap (𝓡 3) (collarModel 2) (D.map k) q ∈ M.link.support ↔
        tangentMap (𝓡 3) (collarModel 2) (inl ∘ D.map k) q ∈
          tangentMap (collarModel 2) (collarModel 2) inl '' M.link.support ∪
            tangentMap (collarModel 2) (collarModel 2) inr '' N.link.support
      rw [tangentMap_comp_at q (hl.mdifferentiable (by simp) _)
        ((D.isEmbedding k).2.2.1.mdifferentiable (by simp) _)]
      refine ⟨fun h => Or.inl (mem_image_of_mem _ h), ?_⟩
      rintro (⟨u, hu, e⟩ | ⟨u, -, e⟩)
      · rwa [injective_tangentMap_of_injective hl G.inl_injective e] at hu
      · exact absurd (congrArg Bundle.TotalSpace.proj e).symm (hne _ _)
    · show (E.link k).support = _
      rw [E.support_link k]
      ext q
      show tangentMap (𝓡 3) (collarModel 2) (E.map k) q ∈ N.link.support ↔
        tangentMap (𝓡 3) (collarModel 2) (inr ∘ E.map k) q ∈
          tangentMap (collarModel 2) (collarModel 2) inl '' M.link.support ∪
            tangentMap (collarModel 2) (collarModel 2) inr '' N.link.support
      rw [tangentMap_comp_at q (hr.mdifferentiable (by simp) _)
        ((E.isEmbedding k).2.2.1.mdifferentiable (by simp) _)]
      refine ⟨fun h => Or.inr (mem_image_of_mem _ h), ?_⟩
      rintro (⟨u, -, e⟩ | ⟨u, hu, e⟩)
      · exact absurd (congrArg Bundle.TotalSpace.proj e) (hne _ _)
      · rwa [injective_tangentMap_of_injective hr G.inr_injective e] at hu

end LinkedBordism.ClosedPieces

namespace SpinLinkedBordism

variable {r : ℕ} {a : ℂˣ} {x y : ℂ}
  {M N : SpinLinkedBordism BordismB.ExtendedSpinSurface.empty BordismB.ExtendedSpinSurface.empty}

/-- **Gluing along the empty surface multiplies the spin theta.** -/
theorem IsSpinThetaValue.comp (hκ : LinkDiagram.bhmvKappa (2 * r) a ≠ 0)
    (hx : M.IsSpinThetaValue r a x) (hy : N.IsSpinThetaValue r a y) :
    (M.comp N).IsSpinThetaValue r a (x * y) := by
  obtain ⟨D, v, hv, rfl⟩ := hx
  obtain ⟨E, w, hw, rfl⟩ := hy
  refine ⟨D.comp E, fun k : Fin (D.n + E.n) => Sum.elim v w (finSumFinEquiv.symm k),
    fun k => ?_, ?_⟩
  · let DE := D.comp E
    have h : ∀ k : Fin D.n ⊕ Fin E.n,
        ∃ s : OffClass (Sum.elim D.piece E.piece k).orientation
          (Sum.rec (motive := fun k => FramedLink (𝓡 3) (Sum.elim D.piece E.piece k).carrier)
            D.link E.link k).image,
        IsStructureClass (M.comp N).spin
          (Sum.rec (motive := fun k => (Sum.elim D.piece E.piece k).carrier →
              (M.comp N).bordism.carrier)
            (fun k => (M.bordism.gluing N.bordism).inl ∘ D.map k)
            (fun k => (M.bordism.gluing N.bordism).inr ∘ E.map k) k) s ∧
        IsSpinPairValue r a (Sum.elim D.piece E.piece k).orientation
          (Sum.rec (motive := fun k => FramedLink (𝓡 3) (Sum.elim D.piece E.piece k).carrier)
            D.link E.link k) (fun _ => X) (fun _ => 1) s (Sum.elim v w k) := by
      rintro (k | k)
      · obtain ⟨s, hs, hsv⟩ := hv k
        exact ⟨s, isStructureClass_comp (Z' := M.comp N)
          (M.bordism.contMDiff_one_gluing_inl N.bordism)
          (M.bordism.preserves_gluing_inl N.bordism)
          (fun x hx => (M.inl_mem_linkFree_iff N.toLinkedBordism x).2 hx)
          (isSpinComp_comp M N).1 D k hs, hsv⟩
      · obtain ⟨s, hs, hsv⟩ := hw k
        exact ⟨s, isStructureClass_comp (Z' := M.comp N)
          (M.bordism.contMDiff_one_gluing_inr N.bordism)
          (M.bordism.preserves_gluing_inr N.bordism)
          (fun x hx => (M.inr_mem_linkFree_iff N.toLinkedBordism x).2 hx)
          (isSpinComp_comp M N).2 E k hs, hsv⟩
    exact h (finSumFinEquiv.symm k)
  · show _ = LinkDiagram.bhmvKappa (2 * r) a ^ (M.toLinkedBordism.comp N.toLinkedBordism).weight *
      ∏ k : Fin (D.n + E.n), _
    have : IsEmpty BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther.surface.carrier :=
      inferInstanceAs (IsEmpty BordismB.ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier)
    rw [finSumFinEquiv.symm.prod_comp, Fintype.prod_sum_type, LinkedBordism.weight_comp_of_isEmpty,
      zpow_add₀ hκ]
    simp only [Sum.elim_inl, Sum.elim_inr]
    ring

/-- Composites along the empty surface have the components of both parts. -/
theorem card_connectedComponents_comp :
    Nat.card (ConnectedComponents (M.comp N).bordism.carrier) =
      Nat.card (ConnectedComponents M.bordism.carrier) +
        Nat.card (ConnectedComponents N.bordism.carrier) := by
  obtain ⟨D⟩ := M.toLinkedBordism.nonempty_closedPieces
  obtain ⟨E⟩ := N.toLinkedBordism.nonempty_closedPieces
  rw [D.card_connectedComponents, E.card_connectedComponents]
  exact (D.comp E).card_connectedComponents

end SpinLinkedBordism

end Canon

namespace BordismB.ExtendedSpinSurface

open Canon (SpinLinkedBordism)
open Canon.SpinLinkedBordism (idCylinder)
open Canon.SpinModular (IsSpinRoot)

variable {r : ℕ} {a : ℂˣ}

/-- The value of a closed morphism: two to the number of components times the spin theta. -/
def tau (r : ℕ) (a : ℂˣ) (f : 𝟙_ ExtendedSpinSurface ⟶ 𝟙_ ExtendedSpinSurface) : ℂ :=
  let W := (homMk_surjective f).choose
  2 ^ Nat.card (ConnectedComponents W.bordism.carrier) *
    (W.exists_isSpinThetaValue r a).choose

/-- **The value is read on any representative.** -/
theorem tau_homMk (ha : IsSpinRoot r a) {W : SpinLinkedBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty}
    {z : ℂ} (hz : W.IsSpinThetaValue r a z) :
    tau r a (homMk W) = 2 ^ Nat.card (ConnectedComponents W.bordism.carrier) * z := by
  obtain ⟨W₀, hW₀, hdef⟩ : ∃ W₀ : SpinLinkedBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty,
      W₀.IsEquivalent W ∧ tau r a (homMk W) =
        2 ^ Nat.card (ConnectedComponents W₀.bordism.carrier) *
          (W₀.exists_isSpinThetaValue r a).choose :=
    ⟨_, homMk_eq_iff.1 (homMk_surjective (homMk W)).choose_spec, rfl⟩
  rw [hdef, (Canon.SpinLinkedBordism.existsUnique_isSpinThetaValue ha W).unique
    ((W₀.exists_isSpinThetaValue r a).choose_spec.of_isEquivalent hW₀) hz]
  obtain ⟨-, φ, -, hφ, -, -, hl, -⟩ := hW₀
  obtain ⟨D⟩ := W₀.toLinkedBordism.nonempty_closedPieces
  rw [D.card_connectedComponents, (D.pushforward φ
    ((_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).1 hφ) hl).card_connectedComponents]
  rfl

/-- On a connected bordism the value is twice the spin theta. -/
theorem tau_homMk_of_connectedSpace (ha : IsSpinRoot r a)
    {W : SpinLinkedBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty}
    [ConnectedSpace W.bordism.carrier] {z : ℂ} (hz : W.IsSpinThetaValue r a z) :
    tau r a (homMk W) = 2 * z := by
  rw [tau_homMk ha hz, Nat.card_unique, pow_one]

/-- **The empty morphism has the value one.** -/
theorem tau_id (ha : IsSpinRoot r a) : tau r a (𝟙 (𝟙_ ExtendedSpinSurface)) = 1 := by
  let W := idCylinder ExtendedSpinSurface.empty
  have : IsEmpty W.bordism.carrier :=
    Prod.isEmpty_left (α := ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier)
  have hz : W.IsSpinThetaValue r a 1 := by
    obtain ⟨D⟩ := W.toLinkedBordism.nonempty_closedPieces
    have : IsEmpty (Fin D.n) := ⟨fun i => isEmptyElim (α := W.bordism.carrier)
      (D.map i (Classical.arbitrary _))⟩
    refine ⟨D, fun _ => 1, isEmptyElim, ?_⟩
    rw [Finset.prod_of_isEmpty, mul_one]
    exact (zpow_zero _).symm
  have : IsEmpty (ConnectedComponents W.bordism.carrier) :=
    ⟨fun c => isEmptyElim (ConnectedComponents.surjective_coe c).choose⟩
  show tau r a (homMk W) = 1
  rw [tau_homMk ha hz, Nat.card_of_isEmpty, pow_zero, mul_one]

/-- **Values are multiplicative.** -/
theorem tau_comp (ha : IsSpinRoot r a) (f g : 𝟙_ ExtendedSpinSurface ⟶ 𝟙_ ExtendedSpinSurface) :
    tau r a (f ≫ g) = tau r a f * tau r a g := by
  obtain ⟨M, rfl⟩ := homMk_surjective f
  obtain ⟨N, rfl⟩ := homMk_surjective g
  obtain ⟨x, hx⟩ := M.exists_isSpinThetaValue r a
  obtain ⟨y, hy⟩ := N.exists_isSpinThetaValue r a
  have hκ : Canon.LinkDiagram.bhmvKappa (2 * r) a ≠ 0 :=
    Canon.LinkDiagram.bhmvKappa_ne_zero (p := 2 * r) (by
      rw [← mul_assoc]
      exact ha.primitive) (by have := ha.pos; have := Nat.le_of_dvd ha.pos ha.four_dvd; omega)
  rw [tau_homMk ha hx, tau_homMk ha hy]
  show tau r a (homMk (M.comp N)) = _
  rw [tau_homMk ha (hx.comp hκ hy), SpinLinkedBordism.card_connectedComponents_comp, pow_add]
  ring

end BordismB.ExtendedSpinSurface

end
