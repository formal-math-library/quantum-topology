/-
The forward formula of closed linked bordisms.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.CarriedBack
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Closed
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.ForwardBands
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Pieces
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.RigidClass
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.ThetaPieces
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The forward formula of closed linked bordisms

The classes twisted on the link of a closed linked bordism are the families of classes of its
pieces twisted on their links.  So the sum over the classes of the spin values, each times the
signs of the class on band loops, is the product over the pieces of the sums in connected
manifolds, and with the forward formula of each piece it is the combination of the values of `θ`
with the copies of the bands.

## Main results

* `Canon.SpinModular.finite_twistedClasses`
* `Canon.LinkedBordism.hasForwardFormula`
* `Canon.LinkedBordism.hasForwardFormula_of_isThetaValue`
-/

noncomputable section

open Set Function Module Polynomial TopologicalSpace
open scoped Manifold ContDiff Real
open Manifold.OrientedFrameBundle (IsBandLoop proj)

namespace Canon

namespace SpinModular

open _root_.SpinModular (HasTurnValue)

/-- A connected closed manifold has finitely many classes twisted on a link. -/
theorem finite_twistedClasses {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    (L : FramedLink (𝓡 3) M.carrier) :
    {s : OffClass M.orientation L.image |
      HasTurnValue (1 : ZMod 2) s ∧ IsTwistedClass s}.Finite := by
  obtain ⟨F, τ, ψ, σ, hτ, g⟩ := exists_isSurgeryGluing M
  obtain ⟨D, g', R, -, hRF, -, -, ι, -, hR, -⟩ := exists_readings g L (FramedLink.emptyLink _ _)
    (disjoint_left.2 fun x _ hx => (FramedLink.mem_image.1 hx).choose.elim0)
  obtain ⟨Cls, -, hbij⟩ := exists_bijOn_classes hτ g' hRF hR
  exact hbij.image_eq ▸ (Set.toFinite _).image Cls

/-- The sign opposite to a unit is the parity sign of one more than its class. -/
theorem paritySign_one_add_signEquiv (u : ℤˣ) :
    paritySign (1 + signEquiv (Additive.ofMul u)) = -((u : ℤ) : ℂ) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [ofMul_one, map_zero, add_zero, paritySign_one]
    norm_num
  · rw [signEquiv_neg_one, show (1 + 1 : ZMod 2) = 0 from rfl, AddChar.map_zero_eq_one]
    norm_num

end SpinModular

namespace LinkedBordism

open _root_.Canon.SpinModular (OffClass IsStructureClass IsTwistedClass IsSpinPairValue IsSpinRoot
  fermionColour paritySign)
open _root_.SpinModular (HasTurnValue)

namespace ClosedPieces

variable {W : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
  BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther} (D : W.ClosedPieces)

/-- The embedding of a piece keeps the orientations. -/
theorem preserves_map (l : Fin D.n) :
    (_root_.Manifold.Orientation.ofOther (D.piece l).orientation).Preserves W.bordism.orientationB
      (D.map l) :=
  (_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).2 (D.isEmbedding l).2.2.2

/-- A point of a piece goes off the link exactly when it is off the part of the link. -/
theorem map_mem_linkFree_iff (l : Fin D.n) (x : (D.piece l).carrier) :
    D.map l x ∈ W.linkFree ↔ x ∉ (D.link l).image :=
  mem_linkFree.trans D.map_mem_image_iff.not

/-- **The twisted classes are the families of twisted classes of the pieces.** -/
theorem exists_pieceClasses :
    ∃ cls : W.TwistedClass → ∀ l, OffClass (D.piece l).orientation (D.link l).image,
      (∀ Q l, IsStructureClass Q.1 (D.map l) (cls (Quotient.mk _ Q) l)) ∧
        BijOn cls univ {s | ∀ l, HasTurnValue (1 : ZMod 2) (s l) ∧ IsTwistedClass (s l)} := by
  have hc : ∀ l, ContMDiff (𝓡 3) (collarModel 2) 1 (D.map l) := fun l =>
    (D.isEmbedding l).2.2.1.contMDiff.of_le (by simp)
  choose cls hcls using fun (C : W.TwistedClass) l =>
    (SpinModular.existsUnique_isStructureClass (V := W.linkFree) (X := (D.link l).image)
      (D.preserves_map l) (hc l) (Bordism.finrank_collarModel 2)
      (fun x => (D.map_mem_linkFree_iff l x).2) (Quotient.out C).1).exists
  have hQ : ∀ Q l, IsStructureClass Q.1 (D.map l) (cls (Quotient.mk _ Q) l) := fun Q l γ δ h => by
    rw [hcls (Quotient.mk _ Q) l γ δ h]
    refine congrArg (fun u : ℤˣ => signEquiv (Additive.ofMul u)) ?_
    exact congrArg (W.classSign δ) (Quotient.out_eq (Quotient.mk W.twistedSetoid Q))
  refine ⟨cls, hQ, fun c _ l => ?_, fun c₁ _ c₂ _ h => ?_, fun s hs => ?_⟩
  · induction c using Quotient.inductionOn with
    | h Q => exact ⟨(hQ Q l).hasTurnValue (D.preserves_map l) (hc l) (Bordism.finrank_collarModel 2)
        fun x => (D.map_mem_linkFree_iff l x).2,
      (hQ Q l).isTwistedClass (D.preserves_map l) (D.isEmbedding l).2.2.1 (D.isEmbedding l).2.1
        (Bordism.finrank_collarModel 2) (D.map_mem_linkFree_iff l)
        fun x hx => Q.2 _ (D.map_mem_image_iff.2 hx)⟩
  · induction c₁, c₂ using Quotient.inductionOn₂ with
    | h Q Q' =>
      refine Quotient.sound (_root_.Manifold.RigidSpinStructure.isPullback_id_symm ?_)
      obtain ⟨k, hk⟩ : ∃ k, Q'.1 = Q.1.gauge k := by
        refine _root_.Manifold.RigidSpinStructure.exists_eq_gauge_of_forall_loop Q.1 Q'.1
          fun p ℓ => ?_
        obtain ⟨c, hc'⟩ := FundamentalGroup.exists_circleMap ℓ
        rw [← _root_.Manifold.RigidSpinStructure.transport_toFun,
          ← _root_.Manifold.RigidSpinStructure.transport_toFun,
          ← Q.1.transport.toFun_congr (FundamentalGroup.circleLoop c) ℓ hc',
          ← Q'.1.transport.toFun_congr (FundamentalGroup.circleLoop c) ℓ hc']
        -- the feet of the curve lie in one piece
        let foot : C(Circle, W.bordism.carrier) :=
          ⟨fun z => ((proj (o := W.freeOrientation) (c z) : W.linkFree) : W.bordism.carrier),
            continuous_subtype_val.comp (((continuous_fst.comp continuous_subtype_val)).comp
              c.continuous)⟩
        obtain ⟨l, hl⟩ := mem_iUnion.1 (D.cover.ge (mem_univ (foot 1)))
        obtain ⟨g, hg⟩ := SpinModular.exists_carriedBack (D.preserves_map l)
          (D.isEmbedding l).2.2.1 (D.isEmbedding l).2.1 (Bordism.finrank_collarModel 2)
          (fun x => (D.map_mem_linkFree_iff l x).1) c fun z =>
            (isPreconnected_range foot.continuous).subset_isClopen (D.isClopen_range l)
              ⟨_, mem_range_self 1, hl⟩ (mem_range_self z)
        exact signEquiv.injective.eq_iff.1 (((hQ Q l g c hg).symm.trans
          (DFunLike.congr_fun (congrFun h l) _)).trans (hQ Q' l g c hg))
      exact _root_.Manifold.RigidSpinStructure.isPullback_id_iff.2 ⟨k, fun _ hp => hp.elim, hk⟩
  · obtain ⟨q, hq⟩ := SpinModular.exists_isStructureClass_of_hasTurnValue (V := W.linkFree)
      (φ := D.map) D.preserves_map (fun l => (D.isEmbedding l).2.2.1)
      (fun l => (D.isEmbedding l).2.1) (Bordism.finrank_collarModel 2) D.map_mem_linkFree_iff
      D.disjoint (fun z _ => mem_iUnion.1 (D.cover.ge (mem_univ z))) s fun l => (hs l).1
    have htw : ∀ a ∈ W.link.image, q.IsTwistedAt a := fun a ha => by
      obtain ⟨l, x, rfl⟩ := mem_iUnion.1 (D.cover.ge (mem_univ a))
      exact (hq l).isTwistedAt (D.preserves_map l) (D.isEmbedding l).2.2.1
        (Bordism.finrank_collarModel 2) (fun y => (D.map_mem_linkFree_iff l y).2) (hs l).2
        (D.map_mem_image_iff.1 ha)
    refine ⟨Quotient.mk _ ⟨q, htw⟩, mem_univ _, funext fun l => ?_⟩
    exact (SpinModular.existsUnique_isStructureClass (V := W.linkFree) (X := (D.link l).image)
      (D.preserves_map l) (hc l) (Bordism.finrank_collarModel 2)
      (fun x => (D.map_mem_linkFree_iff l x).2) q).unique (hQ ⟨q, htw⟩ l) (hq l)

end ClosedPieces

variable {W : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
  BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther}
  {Z : SpinLinkedBordism BordismB.ExtendedSpinSurface.empty BordismB.ExtendedSpinSurface.empty → ℂ}
  {hZ : ∀ M N, M.IsEquivalent N → Z M = Z N}
  {θ : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
    BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther → ℂ} {r : ℕ} {a : ℂˣ}

/-- **The forward formula of closed linked bordisms**, for functions that are on pieces the
products of the invariants of the pairs and of the spin values. -/
theorem hasForwardFormula (ha : IsSpinRoot r a)
    (hθ : ∀ (V : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
      BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther) (D : V.ClosedPieces)
      (v : Fin D.n → ℂ),
      (∀ l, (D.piece l).IsPairValue (2 * r) a (D.link l) (v l)) →
        θ V = LinkDiagram.bhmvKappa (2 * r) a ^ V.weight * ∏ l, v l)
    (hval : ∀ (V : SpinLinkedBordism BordismB.ExtendedSpinSurface.empty
        BordismB.ExtendedSpinSurface.empty) (D : V.toLinkedBordism.ClosedPieces)
      (s : ∀ l, OffClass (D.piece l).orientation (D.link l).image) (v : Fin D.n → ℂ),
      (∀ l, IsStructureClass V.spin (D.map l) (s l)) →
      (∀ l, IsSpinPairValue r a (D.piece l).orientation (D.link l) (fun _ => X) (fun _ => 1)
        (s l) (v l)) →
        Z V = 2 ^ D.n * (LinkDiagram.bhmvKappa (2 * r) a ^ V.weight * ∏ l, v l)) :
    W.HasForwardFormula hZ θ (fermionColour r) := by
  classical
  have hp : 3 ≤ 2 * r := by have := Nat.le_of_dvd ha.pos ha.four_dvd; omega
  have hA : IsPrimitiveRoot (a : ℂ) (2 * (2 * r)) := by
    rw [show 2 * (2 * r) = 4 * r by ring]
    exact ha.primitive
  obtain ⟨D⟩ := nonempty_closedPieces W
  obtain ⟨cls, hcls, hbij⟩ := D.exists_pieceClasses
  let T : ∀ l, Set (OffClass (D.piece l).orientation (D.link l).image) :=
    fun l => {s | HasTurnValue (1 : ZMod 2) s ∧ IsTwistedClass s}
  have hT : ∀ l, (T l).Finite := fun l => SpinModular.finite_twistedClasses (D.link l)
  have hfin : Finite W.TwistedClass :=
    Set.finite_univ_iff.1 (Set.Finite.of_finite_image (hbij.image_eq ▸ Set.Finite.pi' hT)
      hbij.injOn)
  refine ⟨hfin, fun n e γ he hγ L hL hLs => ?_⟩
  -- the spin values on the pieces
  have hzex : ∀ (l) (s : OffClass (D.piece l).orientation (D.link l).image), ∃ z,
      HasTurnValue (1 : ZMod 2) s → IsTwistedClass s → IsSpinPairValue r a (D.piece l).orientation
        (D.link l) (fun _ => X) (fun _ => 1) s z := fun l s => by
    by_cases h : HasTurnValue (1 : ZMod 2) s ∧ IsTwistedClass s
    · obtain ⟨z, hz⟩ := SpinModular.exists_isSpinPairValue r a (D.link l) (fun _ => X) h.1 h.2
      exact ⟨z, fun _ _ => hz⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose z hz using hzex
  have hZval : ∀ C, W.twistedValue hZ C =
      2 ^ D.n * (LinkDiagram.bhmvKappa (2 * r) a ^ W.weight * ∏ l, z l (cls C l)) := fun C =>
    Quotient.inductionOn C fun Q => hval (SpinLinkedBordism.closedWith W Q.2) D _ _
      (fun l => hcls Q l) fun l =>
        hz l _ (hbij.mapsTo (mem_univ (Quotient.mk _ Q)) l).1
          (hbij.mapsTo (mem_univ (Quotient.mk _ Q)) l).2
  -- the bands of each piece
  obtain ⟨lab, e', hee, hfam⟩ := D.exists_bandFamily_lift he.subtype_val
  let m : Fin D.n → ℕ := fun l => Fintype.card {c // lab c = l}
  let ε : (Σ l, Fin (m l)) ≃ Fin n :=
    (Equiv.sigmaCongrRight fun l => (Fintype.equivFin {c // lab c = l}).symm).trans
      (Equiv.sigmaFiberEquiv lab)
  have hε : ∀ p, lab (ε p) = p.1 := fun p => ((Fintype.equivFin {c // lab c = p.1}).symm p.2).2
  have hεinj : ∀ l, Injective fun j => ε ⟨l, j⟩ := fun l j j' h =>
    eq_of_heq (Sigma.mk.inj (ε.injective h)).2
  have hb : ∀ l j, ∃ b : ℝ × ℝ → (D.piece l).carrier, ∀ p, D.map l (b p) = e (ε ⟨l, j⟩) p := by
    intro l j
    suffices ∀ c, lab c = l → ∃ b : ℝ × ℝ → (D.piece l).carrier, ∀ p, D.map l (b p) = e c p from
      this _ (hε ⟨l, j⟩)
    rintro c rfl
    exact ⟨e' c, hee c⟩
  choose b hb using hb
  have hbf : ∀ l, Skein.IsBandFamily (𝓡 3) (b l) := fun l => hfam _ _ (hεinj l) l (b l) (hb l)
  have hboff : ∀ l j p, b l j p ∉ (D.link l).image := fun l j p =>
    (D.map_mem_linkFree_iff l _).1 (hb l j p ▸ (e (ε ⟨l, j⟩) p).2)
  -- their curves of frames
  have hg : ∀ l j, ∃ g : C(Circle, ↥(framesOver (D.piece l).orientation (D.link l).imageᶜ)),
      ∀ z, SpinModular.IsCarriedFrame (D.map l) (g z).1 (γ (ε ⟨l, j⟩) z) := fun l j => by
    refine SpinModular.exists_carriedBack (D.preserves_map l) (D.isEmbedding l).2.2.1
      (D.isEmbedding l).2.1 (Bordism.finrank_collarModel 2)
      (fun x => (D.map_mem_linkFree_iff l x).1) _ fun z => ?_
    obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    rw [show u = 2 * π * (u / (2 * π)) by field_simp, (hγ _).proj_eq]
    exact ⟨_, hb l j _⟩
  choose g hg using hg
  have hgb : ∀ l j, SpinModular.IsBandFrameCurve (bandCoreLink (hbf l)) j
      ((⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(framesOver (D.piece l).orientation (D.link l).imageᶜ),
          PositiveFrames (D.piece l).orientation 3)).comp (g l j)) := fun l j =>
    SpinModular.isBandFrameCurve_of_isCarriedFrame (D.isEmbedding l).2.2.1 (D.isEmbedding l).2.1
      (Bordism.finrank_collarModel 2) (hbf l) j
      (fun t => (he.1 _).mdifferentiableAt (by simp)) (hb l j) (hγ _) (hg l j)
  have hsign : ∀ C l j, -((W.classSign (γ (ε ⟨l, j⟩)) C : ℤ) : ℂ) =
      paritySign (1 + cls C l (closedCurveClass (g l j))) := fun C l j =>
    Quotient.inductionOn C fun Q => by
      rw [hcls Q l (g l j) _ (hg l j), SpinModular.paritySign_one_add_signEquiv]
      rfl
  -- the links on the pieces with the copies
  have hdisj : ∀ l (i : Fin (m l) → ℕ), Disjoint (D.link l).image (bandCopies (hbf l) i).image :=
    fun l i => disjoint_left.2 fun x hx hx' => by
      obtain ⟨q, hq, rfl⟩ := hx'
      obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hq
      exact hboff l _ _ hx
  let Ls : ∀ l, (Fin (m l) → ℕ) → FramedLink (𝓡 3) (D.piece l).carrier := fun l i =>
    (D.link l).union (bandCopies (hbf l) i) (hdisj l i)
  have hLls : ∀ l i, (Ls l i).support = (D.link l).support ∪ ⋃ j, ⋃ k : Fin (i j),
      range (bandLongitude (𝓡 3) (b l j) (copyHeight (i j) k)) := fun l i => by
    rw [FramedLink.support_union, support_bandCopies]
  choose v hv using fun l i => (D.piece l).exists_isPairValue hp hA (Ls l i)
  -- the pieces of the bordism with the copies
  have hpre : ∀ (i : Fin n → ℕ) l, (Ls l fun j => i (ε ⟨l, j⟩)).support =
      tangentMap (𝓡 3) (collarModel 2) (D.map l) ⁻¹' (L i).support := by
    intro i l
    have hinj : Injective (tangentMap (𝓡 3) (collarModel 2) (D.map l)) := by
      rintro ⟨x, u⟩ ⟨x', u'⟩ q
      obtain rfl : x = x' := (D.isEmbedding l).2.1 (congrArg Bundle.TotalSpace.proj q)
      exact congrArg _ ((bijective_differential ((D.isEmbedding l).2.2.1 x) (by simp)).injective
        (eq_of_heq (Bundle.TotalSpace.mk.inj q).2))
    have hcopy : ∀ j h u, tangentMap (𝓡 3) (collarModel 2) (D.map l)
        (bandLongitude (𝓡 3) (b l j) h u) =
          bandLongitude (collarModel 2) (Subtype.val ∘ e (ε ⟨l, j⟩)) h u := fun j h u => by
      rw [tangentMap_bandLongitude ((D.isEmbedding l).2.2.1.mdifferentiable (by simp) _)
        (((hbf l).1 j).mdifferentiableAt (by simp)),
        show D.map l ∘ b l j = Subtype.val ∘ e (ε ⟨l, j⟩) from funext (hb l j)]
    rw [hLls, hLs, preimage_union, ← D.support_link l]
    refine congrArg _ (Subset.antisymm ?_ fun q hq => ?_)
    · simp only [iUnion_subset_iff]
      rintro j k _ ⟨u, rfl⟩
      exact mem_iUnion.2 ⟨ε ⟨l, j⟩, mem_iUnion.2 ⟨k, u, (hcopy j _ u).symm⟩⟩
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hq
      obtain ⟨k, u, hu⟩ := mem_iUnion.1 hc
      obtain ⟨⟨l', j⟩, rfl⟩ := ε.surjective c
      obtain rfl : l' = l := D.eq_of_map_eq ((hb l' j (u, _)).trans
        (congrArg Bundle.TotalSpace.proj hu))
      exact mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨k, u, hinj ((hcopy j _ u).trans hu)⟩⟩
  have hθi : ∀ i, θ (W.toWeightedBordism.withLink (L i) (hL i)) =
      LinkDiagram.bhmvKappa (2 * r) a ^ W.weight * ∏ l, v l fun j => i (ε ⟨l, j⟩) := fun i =>
    hθ (W.toWeightedBordism.withLink (L i) (hL i))
      ⟨D.n, D.piece, D.map, fun l => Ls l fun j => i (ε ⟨l, j⟩), D.isEmbedding, D.disjoint,
        D.cover, hpre i⟩ _ fun l => hv l _
  -- both sides as products over the pieces
  have hTfin : {s : ∀ l, OffClass (D.piece l).orientation (D.link l).image |
      ∀ l, HasTurnValue (1 : ZMod 2) (s l) ∧ IsTwistedClass (s l)}.Finite := Set.Finite.pi' hT
  have hprod : ∀ f : Fin n → ℂ, ∏ c, f c = ∏ l, ∏ j, f (ε ⟨l, j⟩) := fun f => by
    rw [← ε.prod_comp, Fintype.prod_sigma]
  have hcard : Nat.card (ConnectedComponents W.bordism.carrier) = D.n := D.card_connectedComponents
  calc ((2 : ℂ) ^ Nat.card (ConnectedComponents W.bordism.carrier))⁻¹ *
        ∑ᶠ C, (∏ c, -((W.classSign (γ c) C : ℤ) : ℂ)) * W.twistedValue hZ C
      = LinkDiagram.bhmvKappa (2 * r) a ^ W.weight *
          ∑ᶠ C ∈ (univ : Set W.TwistedClass), ∏ l,
            (∏ j, paritySign (1 + cls C l (closedCurveClass (g l j)))) * z l (cls C l) := by
        have := Fintype.ofFinite W.TwistedClass
        rw [finsum_mem_univ]
        simp only [finsum_eq_sum_of_fintype, Finset.mul_sum, hcard]
        refine Finset.sum_congr rfl fun C _ => ?_
        rw [hZval, hprod, Finset.prod_mul_distrib]
        simp only [hsign]
        field_simp
    _ = LinkDiagram.bhmvKappa (2 * r) a ^ W.weight *
          ∏ l, ∑ i ∈ Fintype.piFinset fun _ => (fermionColour r).support,
            (∏ j, (fermionColour r).coeff (i j)) * v l i := by
        rw [finsum_mem_eq_of_bijOn (g := fun s : ∀ l, OffClass (D.piece l).orientation
            (D.link l).image => ∏ l,
              (∏ j, paritySign (1 + s l (closedCurveClass (g l j)))) * z l (s l)) cls hbij
            fun _ _ => rfl,
          finsum_mem_eq_finite_toFinset_sum _ hTfin,
          show hTfin.toFinset = Fintype.piFinset fun l => (hT l).toFinset from
            Finset.ext fun s => by simp [T],
          ← Finset.prod_univ_sum (fun l => (hT l).toFinset) fun l s =>
            (∏ j, paritySign (1 + s (closedCurveClass (g l j)))) * z l s]
        refine congrArg _ (Finset.prod_congr rfl fun l _ => ?_)
        rw [← finsum_mem_eq_finite_toFinset_sum _ (hT l)]
        exact ha.finsum_prod_sign_mul_eq_sum_copies (D.link l) (hbf l)
          (fun j s u _ => hboff l j _) (hgb l) (hz l) (Ls l) (hLls l) (v l) (hv l)
    _ = _ := by
        rw [Finset.prod_univ_sum, Finset.mul_sum]
        refine Finset.sum_nbij' (fun x c => x (ε.symm c).1 (ε.symm c).2)
          (fun i l j => i (ε ⟨l, j⟩)) (fun x hx => ?_) (fun i hi => ?_)
          (fun x _ => ?_) (fun i _ => ?_) fun x _ => ?_
        · simp only [Fintype.mem_piFinset] at hx ⊢
          exact fun c => hx _ _
        · simp only [Fintype.mem_piFinset] at hi ⊢
          exact fun l j => hi _
        · funext l j
          exact congrArg (fun p : Σ l, Fin (m l) => x p.1 p.2) (ε.symm_apply_apply ⟨l, j⟩)
        · funext c
          exact congrArg i (ε.apply_symm_apply c)
        · rw [hθi, hprod, Finset.prod_mul_distrib]
          have hx : ∀ l j, x (ε.symm (ε ⟨l, j⟩)).1 (ε.symm (ε ⟨l, j⟩)).2 = x l j := fun l j =>
            congrArg (fun p : Σ l, Fin (m l) => x p.1 p.2) (ε.symm_apply_apply ⟨l, j⟩)
          simp only [hx]
          ring

/-- **The forward formula of `θ_p` and the spin theta**, the latter times two to the number of
components. -/
theorem hasForwardFormula_of_isThetaValue (ha : IsSpinRoot r a)
    {θ₀ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
    (hθ₀ : ∀ V, LinkedBordism.IsThetaValue (2 * r) a V (θ₀ V))
    (hZ₀ : ∀ (V : SpinLinkedBordism BordismB.ExtendedSpinSurface.empty
        BordismB.ExtendedSpinSurface.empty) (z : ℂ),
      V.IsSpinThetaValue r a z →
        Z V = 2 ^ Nat.card (ConnectedComponents V.bordism.carrier) * z) :
    haveI : IsEmpty BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther.surface.carrier :=
      BordismB.ExtendedSurface.isEmpty_surface_empty
    W.HasForwardFormula hZ (fun V => θ₀ V.withEmptySource.withEmptyTarget) (fermionColour r) := by
  have hp : 3 ≤ 2 * r := by have := Nat.le_of_dvd ha.pos ha.four_dvd; omega
  have hA : IsPrimitiveRoot (a : ℂ) (2 * (2 * r)) := by
    rw [show 2 * (2 * r) = 4 * r by ring]
    exact ha.primitive
  have : IsEmpty BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther.surface.carrier :=
    BordismB.ExtendedSurface.isEmpty_surface_empty
  refine hasForwardFormula ha (fun V D v hv => ?_) fun V D s v hs hv => ?_
  · obtain ⟨w, hw, e⟩ := D.exists_eq_thetaValue hθ₀
    refine e.trans (congrArg _ (Finset.prod_congr rfl fun l _ => ?_))
    obtain ⟨Φ, hΦ, -⟩ := (D.piece l).exists_pairFunctional (p := 2 * r) (a := a) hp hA
    exact (hΦ _ _ (hw l)).trans (hΦ _ _ (hv l)).symm
  · refine (hZ₀ V _ ⟨D, v, fun l => ⟨s l, hs l, hv l⟩, rfl⟩).trans ?_
    rw [D.card_connectedComponents]

end LinkedBordism

end Canon

end
