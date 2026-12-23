/-
Closings of lists follow from those with connected bordisms.
-/
import Canon.Bridge.Proofs.Bordism.CollarModel
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.Rearrange
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.Split

/-!
# Closings with connected bordisms

Two theories of extended bordisms have vectors at connected surfaces.  If the numbers of all
lists of them under connected bordisms to the empty surface agree, and one connected closed
number is not zero, then they agree under all bordisms to the empty surface: such a bordism
splits along its components and the list with it.

## Main definitions

* `FieldTheoryResults.Orbifold.pairList`: the products of the pairs of a list.
* `FieldTheoryResults.Orbifold.closing`: the numbers of a pair under a bordism to the empty surface.

## Main results

* `FieldTheoryResults.Orbifold.exists_split_list`: a list splits along a locally constant two-valued
  function.
* `FieldTheoryResults.Orbifold.closing_eq_of_connected`: the reduction.
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory BordismB BordismB.ClosedOrientedManifold Set

noncomputable section

universe v w

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] {obj obj' : BordismB.ExtendedSurface → ModuleCat.{v} k}
  {map : ∀ {S T : BordismB.ExtendedSurface}, ExtendedBordismB S T → (obj S ⟶ obj T)}
  {map' : ∀ {S T : BordismB.ExtendedSurface}, ExtendedBordismB S T → (obj' S ⟶ obj' T)}
  (μ : ∀ S T : BordismB.ExtendedSurface, obj S ⊗ obj T ≅ obj (S.sum T))
  (unit : 𝟙_ (ModuleCat.{v} k) ≅ obj BordismB.ExtendedSurface.empty)
  (μ' : ∀ S T : BordismB.ExtendedSurface, obj' S ⊗ obj' T ≅ obj' (S.sum T))
  (unit' : 𝟙_ (ModuleCat.{v} k) ≅ obj' BordismB.ExtendedSurface.empty)

section Lists

variable {I : Type w} (A : I → BordismB.ExtendedSurface)

/-- The products of the pairs of the atoms of a list. -/
def pairList (p : ∀ a, obj (A a) × obj' (A a)) :
    ∀ l, obj (listSurface A l) × obj' (listSurface A l)
  | .of none => pairUnit unit unit'
  | .of (some a) => p a
  | .mul l l' => pairTensor μ μ' (pairList p l) (pairList p l')

variable {μ unit μ' unit'}
  (H : IsPlainTheory obj (fun {_ _} W => map W) μ unit)
  (H' : IsPlainTheory obj' (fun {_ _} W => map' W) μ' unit')

include H H'

/-- **A list of connected atoms splits along a locally constant two-valued function**, with the
products of its pairs. -/
theorem exists_split_list (hA : ∀ a, ConnectedSpace (A a).surface.carrier)
    (p : ∀ a, obj (A a) × obj' (A a)) :
    ∀ (l : FreeMagma (Option I)) (q : (listSurface A l).surface.carrier → Bool),
      IsLocallyConstant q →
      ∃ (l₁ l₂ : FreeMagma (Option I))
        (f : ((listSurface A l₁).sum (listSurface A l₂)).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
          (listSurface A l).surface.carrier)
        (hf : ((listSurface A l₁).sum (listSurface A l₂)).surface.orientation.Preserves
          (listSurface A l).surface.orientation f),
        (∀ x, q (f (Sum.inl x)) = true) ∧ (∀ x, q (f (Sum.inr x)) = false) ∧
        Carries map map' f hf
          (pairTensor μ μ' (pairList μ unit μ' unit' A p l₁) (pairList μ unit μ' unit' A p l₂))
          (pairList μ unit μ' unit' A p l)
  | .of none, _, _ =>
    ⟨.of none, .of none, _, _, fun x => isEmptyElim (α := (empty 2).carrier) x,
      fun x => isEmptyElim (α := (empty 2).carrier) x,
      Carries.sumEmpty H H' (pairUnit unit unit')⟩
  | .of (some a), q, hq => by
    have : ConnectedSpace (listSurface A (.of (some a))).surface.carrier := hA a
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (listSurface A (.of (some a))).surface.carrier)
    have hc : ∀ x, q x = q x₀ := fun x => hq.apply_eq_of_preconnectedSpace x x₀
    cases hb : q x₀ with
    | true =>
      exact ⟨.of (some a), .of none, _, _, fun x => (hc _).trans hb,
        fun x => isEmptyElim (α := (empty 2).carrier) x, Carries.sumEmpty H H' (p a)⟩
    | false =>
      exact ⟨.of none, .of (some a), _, _, fun x => isEmptyElim (α := (empty 2).carrier) x,
        fun x => (hc _).trans hb, Carries.emptySum H H' (p a)⟩
  | .mul l l', q, hq => by
    obtain ⟨a₁, a₂, f, hf, ha₁, ha₂, hfc⟩ := exists_split_list hA p l (fun x => q (Sum.inl x))
      (hq.comp_continuous continuous_inl)
    obtain ⟨b₁, b₂, f', hf', hb₁, hb₂, hfc'⟩ := exists_split_list hA p l' (fun x => q (Sum.inr x))
      (hq.comp_continuous continuous_inr)
    obtain ⟨g, hg, hgp, hgc⟩ := Carries.middle H H' (pairList μ unit μ' unit' A p a₁)
      (pairList μ unit μ' unit' A p b₁) (pairList μ unit μ' unit' A p a₂)
      (pairList μ unit μ' unit' A p b₂)
    refine ⟨.mul a₁ b₁, .mul a₂ b₂, _, _, ?_, ?_, hgc.trans H H' (hfc.sum H H' hfc')⟩
    · rintro (x | x)
      · exact (congrArg (fun z => q (sumCongr f f' z)) (hgp (.inl (.inl x)))).trans (ha₁ x)
      · exact (congrArg (fun z => q (sumCongr f f' z)) (hgp (.inl (.inr x)))).trans (hb₁ x)
    · rintro (x | x)
      · exact (congrArg (fun z => q (sumCongr f f' z)) (hgp (.inr (.inl x)))).trans (ha₂ x)
      · exact (congrArg (fun z => q (sumCongr f f' z)) (hgp (.inr (.inr x)))).trans (hb₂ x)

end Lists

variable (map map') in
/-- The numbers of a pair of vectors under a bordism to the empty surface. -/
def closing {S : BordismB.ExtendedSurface}
    (W : ExtendedBordismB S BordismB.ExtendedSurface.empty) (p : obj S × obj' S) : k × k :=
  (unit.inv.hom ((map W).hom p.1), unit'.inv.hom ((map' W).hom p.2))

variable {μ unit μ' unit'}
  (H : IsPlainTheory obj (fun {_ _} W => map W) μ unit)
  (H' : IsPlainTheory obj' (fun {_ _} W => map' W) μ' unit')

omit H' in
/-- The number of a product under a union of two bordisms and the cylinder of `∅ ⊔ ∅ ≅ ∅`. -/
theorem number_of_split (H : IsPlainTheory obj (fun {_ _} W => map W) μ unit)
    {S S' : BordismB.ExtendedSurface}
    (W₁ : ExtendedBordismB S BordismB.ExtendedSurface.empty)
    (W₂ : ExtendedBordismB S' BordismB.ExtendedSurface.empty)
    {Q : ExtendedBordismB (BordismB.ExtendedSurface.empty.sum BordismB.ExtendedSurface.empty)
      BordismB.ExtendedSurface.empty}
    (hQ : (map Q).hom ((μ _ _).hom.hom (unit.hom.hom (1 : k) ⊗ₜ[k] unit.hom.hom (1 : k))) =
      unit.hom.hom (1 : k))
    (X : ExtendedBordismB (S.sum S') BordismB.ExtendedSurface.empty)
    (hX : map X = map (W₁.sum W₂) ≫ map Q) (a : obj S) (b : obj S') :
    unit.inv.hom ((map X).hom ((μ S S').hom.hom (a ⊗ₜ[k] b))) =
      unit.inv.hom ((map W₁).hom a) * unit.inv.hom ((map W₂).hom b) := by
  have e := congrArg (fun F => (ModuleCat.Hom.hom F) (a ⊗ₜ[k] b)) (H.map_sum W₁ W₂)
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at e
  have hline : ∀ z : obj BordismB.ExtendedSurface.empty,
      z = (unit.inv.hom z : k) • unit.hom.hom (1 : k) := fun z => by
    rw [← map_smul, smul_eq_mul, mul_one]
    exact (congrArg (fun F => (ModuleCat.Hom.hom F) z) unit.inv_hom_id).symm
  have h1 : unit.inv.hom (unit.hom.hom (1 : k)) = (1 : k) :=
    congrArg (fun F => (ModuleCat.Hom.hom F) (1 : k)) unit.hom_inv_id
  rw [hX, ModuleCat.comp_apply, e]
  conv_lhs => rw [hline ((map W₁).hom a), hline ((map W₂).hom b), TensorProduct.smul_tmul_smul]
  simp only [map_smul, hQ, h1, smul_eq_mul, mul_one]

include H H'

/-- **A closing splits**: in the class of the union of two bordisms the numbers are the
products, the weights adding up to a constant shift. -/
theorem closing_of_split {S S' : BordismB.ExtendedSurface}
    (X : BordismB (S.sum S').surface BordismB.ExtendedSurface.empty.surface)
    (W₁ : BordismB S.surface BordismB.ExtendedSurface.empty.surface)
    (W₂ : BordismB S'.surface BordismB.ExtendedSurface.empty.surface)
    (h : Hom.mk X = (Hom.mk (W₁.sum W₂)).comp
      (Hom.ofDiffeo (sumEmpty (BordismB.ClosedOrientedManifold.empty 2)) (preserves_sumEmpty _))) :
    ∃ c : ℤ, ∀ (n n' : ℤ) (p : obj S × obj' S) (p' : obj S' × obj' S'),
      closing map map' (unit := unit) (unit' := unit') ⟨X, n + n' + c⟩ (pairTensor μ μ' p p') =
        closing map map' (unit := unit) (unit' := unit') ⟨W₁, n⟩ p *
          closing map map' (unit := unit) (unit' := unit') ⟨W₂, n'⟩ p' := by
  obtain ⟨Q, hQ, hQ₁, hQ₂⟩ := Carries.sumEmpty H H' (pairUnit unit unit')
  let U : ExtendedBordismB (S.sum S')
      (BordismB.ExtendedSurface.empty.sum BordismB.ExtendedSurface.empty) :=
    ExtendedBordismB.sum ⟨W₁, 0⟩ ⟨W₂, 0⟩
  refine ⟨Q.weight - weightShift U.toBordismB Q.toBordismB, fun n n' p p' => ?_⟩
  let X' : ExtendedBordismB (S.sum S') BordismB.ExtendedSurface.empty :=
    ⟨X, n + n' + (Q.weight - weightShift U.toBordismB Q.toBordismB)⟩
  let U' : ExtendedBordismB (S.sum S')
      (BordismB.ExtendedSurface.empty.sum BordismB.ExtendedSurface.empty) :=
    ExtendedBordismB.sum ⟨W₁, n⟩ ⟨W₂, n'⟩
  have hmk : Hom.mk X'.toBordismB = (Hom.mk U'.toBordismB).comp (Hom.mk Q.toBordismB) :=
    h.trans (congrArg _ hQ.symm)
  have hw : X'.weight = U'.weight + Q.weight - weightShift U'.toBordismB Q.toBordismB := by
    show n + n' + (Q.weight - weightShift U.toBordismB Q.toBordismB) =
      n + n' + Q.weight - weightShift U.toBordismB Q.toBordismB
    ring
  exact Prod.ext
    (number_of_split H ⟨W₁, n⟩ ⟨W₂, n'⟩ hQ₁ X' (H.map_of_comp U' Q X' hmk hw) p.1 p'.1)
    (number_of_split H' ⟨W₁, n⟩ ⟨W₂, n'⟩ hQ₂ X' (H'.map_of_comp U' Q X' hmk hw) p.2 p'.2)

variable {I : Type w} (A : I → BordismB.ExtendedSurface) (hA : ∀ a, ConnectedSpace (A a).surface.carrier)
  (p : ∀ a, obj (A a) × obj' (A a))
  (hconn : ∀ l (W : ExtendedBordismB (listSurface A l) BordismB.ExtendedSurface.empty),
    ConnectedSpace W.toBordismB.carrier →
      (closing map map' (unit := unit) (unit' := unit') W (pairList μ unit μ' unit' A p l)).1 =
        (closing map map' (unit := unit) (unit' := unit') W (pairList μ unit μ' unit' A p l)).2)

include hA hconn

/-- **Closings with connected bordisms suffice**, one connected closed number being nonzero. -/
theorem closing_eq_of_connected
    (hne : ∃ N : ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty,
      ConnectedSpace N.toBordismB.carrier ∧
        unit'.inv.hom ((map' N).hom (unit'.hom.hom (1 : k))) ≠ (0 : k))
    (l : FreeMagma (Option I))
    (W : ExtendedBordismB (listSurface A l) BordismB.ExtendedSurface.empty) :
    (closing map map' (unit := unit) (unit' := unit') W (pairList μ unit μ' unit' A p l)).1 =
      (closing map map' (unit := unit) (unit' := unit') W (pairList μ unit μ' unit' A p l)).2 := by
  classical
  have key : ∀ (N : ℕ) (l : FreeMagma (Option I))
      (W : ExtendedBordismB (listSurface A l) BordismB.ExtendedSurface.empty)
      (F : Finset W.toBordismB.carrier), F.card ≤ N →
      (∀ z, ∃ y ∈ F, z ∈ connectedComponent y) →
      (closing map map' (unit := unit) (unit' := unit') W (pairList μ unit μ' unit' A p l)).1 =
        (closing map map' (unit := unit) (unit' := unit') W (pairList μ unit μ' unit' A p l)).2 := by
    intro N
    induction N with
    | zero =>
      intro l W F hF hcov
      have hW : IsEmpty W.toBordismB.carrier := ⟨fun z => by
        obtain ⟨y, hy, -⟩ := hcov z
        simp [Finset.card_eq_zero.1 (Nat.le_zero.1 hF)] at hy⟩
      obtain ⟨M, hM, hM0⟩ := hne
      let B : BordismB (listSurface A (.mul l (.of none))).surface
          BordismB.ExtendedSurface.empty.surface :=
        (W.toBordismB.sum M.toBordismB).relabelOut (sumEmpty _) (preserves_sumEmpty _)
      obtain ⟨c, hc⟩ := closing_of_split H H' B W.toBordismB M.toBordismB
        (Hom.mk_comp_ofDiffeo _ _ _).symm
      have hBc : ConnectedSpace B.carrier :=
        have := hM
        Function.Surjective.connectedSpace (α := M.toBordismB.carrier)
          (β := W.toBordismB.carrier ⊕ M.toBordismB.carrier) (f := Sum.inr)
          (fun z => by
            rcases z with a | b
            exacts [hW.elim a, ⟨b, rfl⟩]) continuous_inr
      have h := hconn _ ⟨B, W.weight + M.weight + c⟩ hBc
      have e := hc W.weight M.weight (pairList μ unit μ' unit' A p l) (pairUnit unit unit')
      have h3 : (closing map map' (unit := unit) (unit' := unit') W
            (pairList μ unit μ' unit' A p l)).1 *
          (closing map map' (unit := unit) (unit' := unit') M (pairUnit unit unit')).1 =
        (closing map map' (unit := unit) (unit' := unit') W
            (pairList μ unit μ' unit' A p l)).2 *
          (closing map map' (unit := unit) (unit' := unit') M (pairUnit unit unit')).2 :=
        (congrArg Prod.fst e).symm.trans (h.trans (congrArg Prod.snd e))
      have h' : (closing map map' (unit := unit) (unit' := unit') M (pairUnit unit unit')).1 =
          (closing map map' (unit := unit) (unit' := unit') M (pairUnit unit unit')).2 :=
        hconn (.of none) M hM
      rw [h'] at h3
      exact mul_right_cancel₀ hM0 h3
    | succ N ih =>
      intro l W F hF hcov
      rcases isEmpty_or_nonempty W.toBordismB.carrier with hW | ⟨⟨z₀⟩⟩
      · exact ih l W ∅ (Nat.zero_le _) fun z => isEmptyElim z
      obtain ⟨x, hx, -⟩ := hcov z₀
      have : LocallyConnectedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) :=
        inferInstanceAs (LocallyConnectedSpace (EuclideanSpace ℝ (Fin 2) × EuclideanHalfSpace 1))
      have : LocallyConnectedSpace (EuclideanHalfSpace (2 + 1)) :=
        collarHomeomorph.symm.isOpenEmbedding.locallyConnectedSpace
      have : LocallyConnectedSpace W.toBordismB.carrier :=
        ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) _
      let U : TopologicalSpace.Opens W.toBordismB.carrier :=
        ⟨connectedComponent x, isOpen_connectedComponent⟩
      have hU : IsClosed (U : Set W.toBordismB.carrier) := isClosed_connectedComponent
      let end₀ := fun y : (listSurface A l).surface.carrier =>
        W.toBordismB.inCollar (Manifold.halfLineMk 0, y)
      have hend : Continuous end₀ :=
        W.toBordismB.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp
          (continuous_const.prodMk continuous_id)
      let q := fun y => decide (end₀ y ∈ U)
      have hq : IsLocallyConstant q := (IsLocallyConstant.iff_exists_open q).2 fun y => by
        by_cases hy : end₀ y ∈ U
        · exact ⟨end₀ ⁻¹' U, U.2.preimage hend, hy, fun y' hy' => by simp_all [q]⟩
        · exact ⟨end₀ ⁻¹' (U : Set W.toBordismB.carrier)ᶜ, hU.isOpen_compl.preimage hend, hy,
            fun y' hy' => by simp_all [q]⟩
      obtain ⟨l₁, l₂, f, hf, hf₁, hf₂, P, hP, hP₁, hP₂⟩ := exists_split_list A H H' hA p l q hq
      let X : ExtendedBordismB ((listSurface A l₁).sum (listSurface A l₂))
          BordismB.ExtendedSurface.empty :=
        ⟨W.toBordismB.relabelIn f hf, P.weight + W.weight - weightShift P.toBordismB W.toBordismB⟩
      have hmk : Hom.mk X.toBordismB = (Hom.mk P.toBordismB).comp (Hom.mk W.toBordismB) := by
        rw [hP, Hom.ofDiffeo_comp_mk]
      have hXW : closing map map' (unit := unit) (unit' := unit') W (pairList μ unit μ' unit' A p l) =
          closing map map' (unit := unit) (unit' := unit') X (pairTensor μ μ' (pairList μ unit μ' unit' A p l₁)
            (pairList μ unit μ' unit' A p l₂)) := by
        refine Prod.ext ?_ ?_
        · simp only [closing]
          rw [← hP₁, H.map_of_comp P W X hmk rfl, ModuleCat.comp_apply]
        · simp only [closing]
          rw [← hP₂, H'.map_of_comp P W X hmk rfl, ModuleCat.comp_apply]
      obtain ⟨W₁, W₂, hsplit, ⟨j₁, hj₁, hr₁⟩, j₂, hj₂, hr₂⟩ := exists_split_cap X.toBordismB U hU
        (fun y => of_decide_eq_true (hf₁ y)) (fun y => of_decide_eq_false (hf₂ y))
      obtain ⟨c, hc⟩ := closing_of_split H H' X.toBordismB W₁ W₂ hsplit
      have hX : X = ⟨X.toBordismB, X.weight - c + 0 + c⟩ := by simp
      have hW₁ : ConnectedSpace W₁.carrier := connectedSpace_iff_univ.2 <| by
        have hc : IsConnected (j₁ ⁻¹' connectedComponent x) :=
          isConnected_connectedComponent.preimage_of_isOpenMap hj₁.injective hj₁.isOpenMap
            (hr₁ ▸ subset_rfl)
        rwa [show j₁ ⁻¹' connectedComponent x = univ from eq_univ_of_forall fun z =>
          hr₁.subset (mem_range_self z)] at hc
      let F' : Finset W₂.carrier := F.preimage j₂ hj₂.injective.injOn
      have hF' : F'.card ≤ N := by
        have h1 : F'.map ⟨j₂, hj₂.injective⟩ ⊆ F := fun y hy => by
          obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hy
          exact Finset.mem_preimage.1 hz
        have h2 : x ∉ F'.map ⟨j₂, hj₂.injective⟩ := fun hy => by
          obtain ⟨z, hz, hzx⟩ := Finset.mem_map.1 hy
          exact hr₂.subset (mem_range_self z)
            (show j₂ z ∈ connectedComponent x from
              (show j₂ z = x from hzx).symm ▸ mem_connectedComponent)
        have h3 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨h1, fun h => h2 (h.symm ▸ hx)⟩)
        have h4 : F'.card < F.card := (Finset.card_map _).symm.trans_lt h3
        exact Nat.lt_succ_iff.1 (h4.trans_le hF)
      have hcov₂ : ∀ z, ∃ y ∈ F', z ∈ connectedComponent y := fun z => by
        obtain ⟨y, hy, hzy⟩ := hcov (j₂ z)
        have hyU : y ∉ connectedComponent x := fun h => hr₂.subset (mem_range_self z)
          (show j₂ z ∈ connectedComponent x by rw [connectedComponent_eq h]; exact hzy)
        obtain ⟨y', rfl⟩ := hr₂.ge hyU
        have hsub : connectedComponent (j₂ y') ⊆ range j₂ :=
          (show IsClopen (range j₂) from ⟨(isCompact_range hj₂.continuous).isClosed,
            hj₂.isOpen_range⟩).connectedComponent_subset (mem_range_self y')
        exact ⟨y', Finset.mem_preimage.2 hy,
          (isPreconnected_connectedComponent.preimage_of_isOpenMap hj₂.injective hj₂.isOpenMap
            hsub).subset_connectedComponent mem_connectedComponent hzy⟩
      rw [hXW, hX, hc]
      exact congrArg₂ (· * ·) (hconn l₁ ⟨W₁, X.weight - c⟩ hW₁) (ih l₂ ⟨W₂, 0⟩ F' hF' hcov₂)
  obtain ⟨F, hF⟩ : ∃ F : Finset W.toBordismB.carrier, ∀ z, ∃ y ∈ F, z ∈ connectedComponent y := by
    have : LocallyConnectedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) :=
      inferInstanceAs (LocallyConnectedSpace (EuclideanSpace ℝ (Fin 2) × EuclideanHalfSpace 1))
    have : LocallyConnectedSpace (EuclideanHalfSpace (2 + 1)) :=
      collarHomeomorph.symm.isOpenEmbedding.locallyConnectedSpace
    have : LocallyConnectedSpace W.toBordismB.carrier :=
      ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) _
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
      (fun y : W.toBordismB.carrier => connectedComponent y)
      (fun _ => isOpen_connectedComponent) fun z _ => mem_iUnion.2 ⟨z, mem_connectedComponent⟩
    exact ⟨F, fun z => by simpa using hF (mem_univ z)⟩
  exact key F.card l W F le_rfl hF

end FieldTheoryResults.Orbifold

end
