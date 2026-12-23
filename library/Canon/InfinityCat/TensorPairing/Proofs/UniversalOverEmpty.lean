import Canon.Bridge.Proofs.InfinityCat.SelfModule.Basic
import Canon.Lemmas.InfinityCat.TensorPairingExistence.CoCartesianEdges
import Canon.InfinityCat.TensorPairing.Proofs.UniversalFromEmpty
import Canon.Lemmas.InfinityCat.BilinearDomain.CoCartesian
import Canon.Lemmas.InfinityCat.BilinearDomain.Transformation
import Canon.Lemmas.InfinityCat.CommutativeModules.LiftInner
import Canon.Lemmas.InfinityCat.ModuleUnit.Action
import Canon.Lemmas.InfinityCat.ModuleUnit.SelfDomain

/-!
# Free values of a pairing, from the sets without points

Let free functors be left adjoint over both bases to underlying functors of left modules and
preserve coCartesian edges.  If the composites of the unit, paired with an object, and a
transformation from the action to the pairing are universal arrows at the pairs over the set
without points then they are at every pair: every pair has a coCartesian edge forgetting its
points, which the action, the free functors and the pairing preserve (Lurie, *Higher algebra*,
Theorem 4.8.4.6).

## Main results

* `InfinityCat.pairingPairs.IsTensor.isUniversalArrow_of_zero`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat.pairingPairs.IsTensor

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌}
  [hMq : Quasicategory M] [hTq : Quasicategory (leftModuleFamily q s r A : SSet.{u})]
  [hSq : Quasicategory (selfModule q)] [hNq : Quasicategory (algebraModules q A)]
  {F : (⟨M, hMq⟩ : SSet.QCat.{u}) ⟶ ⟨leftModuleFamily q s r A, hTq⟩}
  {U : (⟨leftModuleFamily q s r A, hTq⟩ : SSet.QCat.{u}) ⟶ ⟨M, hMq⟩}
  {adj : InfinityCat.Adjunction F U}
  {F₁ : (⟨selfModule q, hSq⟩ : SSet.QCat.{u}) ⟶ ⟨algebraModules q A, hNq⟩}
  {U₁ : (⟨algebraModules q A, hNq⟩ : SSet.QCat.{u}) ⟶ ⟨selfModule q, hSq⟩}
  {adj₁ : InfinityCat.Adjunction F₁ U₁}
  {P : pairingPairs q s r A ⟶ leftModuleFamily q s r A}

/-- **The composites of unit and pairing are universal if they are over the set without
points.** -/
theorem isUniversalArrow_of_zero (h : IsCommutativeModule q s r) (hP : pairingPairs.IsTensor h P)
    (hN : IsCommutativeModule q
      (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A)
      (leftModuleFamily.toAlgebra q (selfModule.toBase q) (selfModule.toAlgebra q) A))
    (hT : IsCommutativeModule q (leftModuleFamily.toBase q s r A)
      (leftModuleFamily.toAlgebra q s r A))
    (hadj : adj.IsOver (lift s r)
      (lift (leftModuleFamily.toBase q s r A) (leftModuleFamily.toAlgebra q s r A)))
    (hFc : ∀ e, IsCoCartesianEdge s e →
      IsCoCartesianEdge (leftModuleFamily.toBase q s r A) (F.hom.app _ e))
    (hadj₁ : adj₁.IsOver (lift (selfModule.toBase q) (selfModule.toAlgebra q))
      (lift (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A)
        (leftModuleFamily.toAlgebra q (selfModule.toBase q) (selfModule.toAlgebra q) A)))
    (hF₁c : ∀ e, IsCoCartesianEdge (selfModule.toBase q) e → IsCoCartesianEdge
      (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A)
      (F₁.hom.app _ e))
    {act : selfDomain q s r ⟶ M} (ha : IsSelfAction h act)
    {θ : pairingPairs q s r A ⊗ Δ[1] ⟶ M}
    (hθ : θ ≫ lift s r = fst _ _ ≫ lift
      (pairingPairs.set q s r A ≫ NMarked.relabel NMarked.keepBoth)
      (bilinearDomain.toAlgebra _ _ s r)) :
    let J := bilinearDomain.mapFst s r F₁.hom (bilinearDomain.components_of_over hadj₁.1).1
      (bilinearDomain.components_of_over hadj₁.1).2
    let J' := bilinearDomain.mapFst s r U₁.hom (bilinearDomain.components_of_over hadj₁.2.1).1
      (bilinearDomain.components_of_over hadj₁.2.1).2
    let unit := bilinearDomain.mapFstFamily s r adj₁.unit
      (bilinearDomain.components_of_comp_lift hadj₁.2.2.1).1
      (bilinearDomain.components_of_comp_lift hadj₁.2.2.1).2
    ι₀ ≫ θ = J' ≫ act → ι₁ ≫ θ = P ≫ U.hom →
      (∀ z : (selfDomain q s r) _⦋0⦌, (selfDomain.toBase q s r).app _ z = NMarked.pt 0 →
        ∀ (a : Edge (act.app _ z) (act.app _ (J'.app _ (J.app _ z))))
          (b : Edge (act.app _ (J'.app _ (J.app _ z))) (U.hom.app _ (P.app _ (J.app _ z))))
          (e : Edge (act.app _ z) (U.hom.app _ (P.app _ (J.app _ z)))),
          a.edge = SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ unit ≫ act) →
          b.edge = SSet.yonedaEquiv (lift (SSet.const (J.app _ z)) (𝟙 Δ[1]) ≫ θ) →
          HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated =
              HomotopyCategory.homMk e.toTruncated →
            IsUniversalArrow U.hom e) →
      ∀ (z : (selfDomain q s r) _⦋0⦌)
        (a : Edge (act.app _ z) (act.app _ (J'.app _ (J.app _ z))))
        (b : Edge (act.app _ (J'.app _ (J.app _ z))) (U.hom.app _ (P.app _ (J.app _ z))))
        (e : Edge (act.app _ z) (U.hom.app _ (P.app _ (J.app _ z)))),
        a.edge = SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ unit ≫ act) →
        b.edge = SSet.yonedaEquiv (lift (SSet.const (J.app _ z)) (𝟙 Δ[1]) ≫ θ) →
        HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated =
            HomotopyCategory.homMk e.toTruncated →
          IsUniversalArrow U.hom e := by
  intro J J' unit hθ₀ hθ₁ hzero z a b e hae hbe habe
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have := h.innerFibration_lift
  have := hT.innerFibration_lift
  let mZ : selfDomain q s r ⟶ NMarked.{u} Unit ⊗ V :=
    lift (selfDomain.toBase q s r ≫ NMarked.relabel NMarked.keepBoth)
      (bilinearDomain.toAlgebra _ _ s r)
  have hS := selfModule.isCommutativeModule h.isSymmetricMonoidal
  have : Quasicategory (NMarked.{u} (Fin 2)) := inferInstanceAs (Quasicategory (nerve _))
  have := (selfDomain.isCoCartesianFibration h).1
  have : Quasicategory (selfDomain q s r) :=
    quasicategory_of_innerFibration (selfDomain.toBase q s r)
  have : Quasicategory (pairingPairs q s r A) := @quasicategory_of_innerFibration _ _ _
    (bilinearDomain.isCoCartesianFibration_toBase hN.comp_eq hN.isCoCartesianFibration
      hN.isCoCartesianEdge_map h).1 inferInstance
  let adjJ := bilinearDomain.mapFstAdjunction s r hadj₁
  have hJ : J ≫ lift (pairingPairs.set q s r A ≫ NMarked.relabel NMarked.keepBoth)
      (bilinearDomain.toAlgebra _ _ s r) = mZ :=
    (bilinearDomain.isOver_mapFstAdjunction_keepBoth s r hadj₁).1
  have hPb : P ≫ lift (leftModuleFamily.toBase q s r A) (leftModuleFamily.toAlgebra q s r A) =
      lift (pairingPairs.set q s r A ≫ NMarked.relabel NMarked.keepBoth)
      (bilinearDomain.toAlgebra _ _ s r) := by
    rw [comp_lift, hP.1.1, hP.1.2.1]
    rfl
  have hact : act ≫ lift s r = mZ := by rw [comp_lift, ha.comp_base, ha.comp_algebra]
  -- the composite transformation
  let x := sectionVertex (π := lift s r) (m := mZ) (P := fun _ => True) act hact trivial
  let w := sectionVertex (π := lift s r) (m := mZ) (P := fun _ => True) (J ≫ J' ≫ act)
    (by rw [← hact]; simp [J, J', comp_lift, ha.comp_base, ha.comp_algebra]) trivial
  let y := sectionVertex
    (π := lift (leftModuleFamily.toBase q s r A) (leftModuleFamily.toAlgebra q s r A))
    (m := mZ) (P := fun _ => True) (J ≫ P) (by rw [Category.assoc, hPb, hJ]) trivial
  let postU := sectionsPostcomposition (M := selfDomain q s r) (m := mZ) (Q := fun _ => True)
    (P := fun _ => True) hadj.2.1 fun _ _ _ => trivial
  have hx : (homVertexEquiv (selfDomain q s r) M).symm x.1 = act :=
    homVertexEquiv_symm_sectionVertex ..
  have hy : (homVertexEquiv (selfDomain q s r) _).symm y.1 = J ≫ P :=
    homVertexEquiv_symm_sectionVertex ..
  have hw : (homVertexEquiv (selfDomain q s r) M).symm w.1 = J ≫ J' ≫ act :=
    homVertexEquiv_symm_sectionVertex ..
  have hUy : (homVertexEquiv (selfDomain q s r) M).symm (postU.app _ y).1 =
      J ≫ P ≫ U.hom := by
    rw [homVertexEquiv_symm_sectionsPostcomposition, hy, Category.assoc]
  obtain ⟨n', hn'⟩ := exists_sectionEdge (x := x) (y := w) (unit ≫ act)
    (by rw [Category.assoc, hact]; simp [unit, mZ, comp_lift])
    (by
      rw [hx, ← Category.assoc, show ι₀ ≫ unit = 𝟙 _ from adjJ.ι₀_unit]
      exact Category.id_comp _)
    (by
      rw [hw, ← Category.assoc, show ι₁ ≫ unit = J ≫ J' from adjJ.ι₁_unit]
      exact Category.assoc _ _ _)
  obtain ⟨t, ht⟩ := exists_sectionEdge (x := w) (y := postU.app _ y) ((J ▷ Δ[1]) ≫ θ)
    (by rw [Category.assoc, hθ, whiskerRight_fst_assoc, hJ])
    (by rw [ι₀_comp_assoc, hθ₀, hw]) (by rw [ι₁_comp_assoc, hθ₁, hUy])
  let SM : SSet.{u} := sectionsWith (lift s r) mZ fun _ => True
  have : Quasicategory SM :=
    inferInstanceAs (Quasicategory (sectionsWith (lift s r) mZ _ : SSet.{u}))
  let n₂ := HomotopyCategory.homMk n'.toTruncated
  let t₂ := HomotopyCategory.homMk t.toTruncated
  obtain ⟨κ, hκ⟩ := TwoCells.exists_homMk_eq (n₂ ≫ t₂)
  -- the components of the composite are composites
  have hcomp : ∀ (k : (selfDomain q s r) _⦋0⦌)
      (a' : Edge (act.app _ k) (act.app _ (J'.app _ (J.app _ k))))
      (b' : Edge (act.app _ (J'.app _ (J.app _ k))) (U.hom.app _ (P.app _ (J.app _ k))))
      (c : Edge (act.app _ k) (U.hom.app _ (P.app _ (J.app _ k)))),
      a'.edge = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ unit ≫ act) →
      b'.edge = SSet.yonedaEquiv (lift (SSet.const (J.app _ k)) (𝟙 Δ[1]) ≫ θ) →
      c.edge = (edgeComponent κ k).edge →
      HomotopyCategory.homMk a'.toTruncated ≫ HomotopyCategory.homMk b'.toTruncated =
        HomotopyCategory.homMk c.toTruncated := fun k a' b' c ha' hb' hc => by
    refine (homMk_comp_eq_of_edge_eq (a₁ := a') (b₁ := b') (c₁ := c) (d₁ := Edge.id _)
      (a := edgeComponent n' k) (b := edgeComponent t k)
      (c := edgeComponent κ k) (d := Edge.id _) ?_ ?_ ?_ hc ?_).trans ?_
    · exact (homMk_edgeComponent_comp hκ.symm k).trans
        ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).symm
    · rw [ha']; change _ = SSet.yonedaEquiv _; rw [hn']
    · rw [hb']
      change _ = SSet.yonedaEquiv _
      rw [ht, ← Category.assoc]
      refine congrArg (fun φ => SSet.yonedaEquiv (φ ≫ θ))
        (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
    · rw [Edge.id_edge, Edge.id_edge, hUy]; rfl
    · exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)
  -- the edge that forgets the points
  obtain ⟨n, hn⟩ := NMarked.exists_pt_eq ((selfDomain.toBase q s r).app _ z)
  obtain ⟨c₁, hc₁z, hc₁b, hc₁⟩ := (selfDomain.isCoCartesianFibration h).2 z
    (NMarked.forgetEdge (Fin 2) n).edge ((NMarked.forgetEdge (Fin 2) n).src_eq.trans hn)
  let c : Edge z ((selfDomain q s r).δ 0 c₁) := Edge.mk c₁ hc₁z rfl
  have hz₀ : (selfDomain.toBase q s r).app _ ((selfDomain q s r).δ 0 c₁) = NMarked.pt 0 := by
    rw [δ_naturality_apply, hc₁b]
    exact (NMarked.forgetEdge (Fin 2) n).tgt_eq
  have hfst : ∀ {K : SSet.{u}} (f : K ⟶ NMarked.{u} Unit) (g : K ⟶ V), lift f g ≫ fst _ _ = f :=
    fun f g => lift_fst f g
  have hbT := hfst (leftModuleFamily.toBase q s r A) (leftModuleFamily.toAlgebra q s r A)
  -- the composite at an object, with the ends of the sections
  have hxk : ∀ k : (selfDomain q s r) _⦋0⦌,
      ((homVertexEquiv (selfDomain q s r) M).symm x.1).app _ k = act.app _ k :=
    fun k => by rw [hx]
  have hyk : ∀ k : (selfDomain q s r) _⦋0⦌,
      ((homVertexEquiv (selfDomain q s r) _).symm y.1).app _ k =
      P.app _ (J.app _ k) := fun k => by rw [hy]; rfl
  let e' : Edge (((homVertexEquiv (selfDomain q s r) M).symm x.1).app _ z)
      (U.hom.app _ (((homVertexEquiv (selfDomain q s r) _).symm y.1).app _ z)) :=
    Edge.mk (edgeComponent κ z).edge (edgeComponent κ z).src_eq ((edgeComponent κ z).tgt_eq.trans
      (congrArg (fun φ => φ.app (op ⦋0⦌) z)
        (homVertexEquiv_symm_sectionsPostcomposition hadj.2.1 _ y)))
  have hu : IsUniversalArrow U.hom e' := by
    refine Adjunction.IsOver.isUniversalArrow_of_forgetEdge (q := q) (pV := snd _ _)
      (pS := fst _ _) hadj ?_ κ c (n := n) ?_ ?_ ?_ ?_ e' rfl
    · simpa only [lift_fst, lift_snd] using hT
    · refine (congrArg (fun φ : selfDomain q s r ⟶ NMarked.{u} Unit => φ.app _ c₁)
        (hfst _ (bilinearDomain.toAlgebra _ _ s r))).trans ?_
      exact (congrArg _ hc₁b).trans (NMarked.relabel_forgetEdge _ n)
    · rw [hbT, hx]
      exact hFc _ (ha.isCoCartesianEdge_map _ hc₁)
    · rw [hbT, hy]
      refine hP.isCoCartesianEdge_map h _ ?_
      exact bilinearDomain.isCoCartesianEdge_mapFst (selfModule.toAlgebra_comp q)
        hS.isCoCartesianFibration hS.isCoCartesianEdge_map h _ _ hN.comp_eq hF₁c hc₁
    · intro c' hc'
      let d : Edge (act.app _ ((selfDomain q s r).δ 0 c₁))
          (U.hom.app _ (P.app _ (J.app _ ((selfDomain q s r).δ 0 c₁)))) :=
        Edge.mk c'.edge (c'.src_eq.trans (hxk _))
          (c'.tgt_eq.trans (congrArg _ (hyk _)))
      have hwk : ∀ k : (selfDomain q s r) _⦋0⦌,
          ((homVertexEquiv (selfDomain q s r) M).symm w.1).app _ k =
          act.app _ (J'.app _ (J.app _ k)) := fun k => by rw [hw]; rfl
      have hUk : ∀ k : (selfDomain q s r) _⦋0⦌,
          ((homVertexEquiv (selfDomain q s r) M).symm (postU.app _ y).1).app _ k =
          U.hom.app _ (P.app _ (J.app _ k)) := fun k => by rw [hUy]; rfl
      let a₀ : Edge (act.app _ ((selfDomain q s r).δ 0 c₁))
          (act.app _ (J'.app _ (J.app _ ((selfDomain q s r).δ 0 c₁)))) :=
        Edge.mk (edgeComponent n' _).edge ((edgeComponent n' _).src_eq.trans (hxk _))
          ((edgeComponent n' _).tgt_eq.trans (hwk _))
      let b₀ : Edge (act.app _ (J'.app _ (J.app _ ((selfDomain q s r).δ 0 c₁))))
          (U.hom.app _ (P.app _ (J.app _ ((selfDomain q s r).δ 0 c₁)))) :=
        Edge.mk (edgeComponent t _).edge ((edgeComponent t _).src_eq.trans (hwk _))
          ((edgeComponent t _).tgt_eq.trans (hUk _))
      have ha₀ : a₀.edge = SSet.yonedaEquiv
          (lift (SSet.const ((selfDomain q s r).δ 0 c₁)) (𝟙 Δ[1]) ≫ unit ≫ act) := by
        change SSet.yonedaEquiv _ = _
        rw [hn']
      have hb₀ : b₀.edge = SSet.yonedaEquiv
          (lift (SSet.const (J.app _ ((selfDomain q s r).δ 0 c₁))) (𝟙 Δ[1]) ≫ θ) := by
        change SSet.yonedaEquiv _ = _
        rw [ht, ← Category.assoc]
        refine congrArg (fun φ => SSet.yonedaEquiv (φ ≫ θ))
          (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
      have hu₀ : IsUniversalArrow U.hom d :=
        hzero _ hz₀ a₀ b₀ d ha₀ hb₀ (hcomp _ a₀ b₀ d ha₀ hb₀ hc')
      exact (hu₀.of_edge_eq (e' := Edge.mk c'.edge (c'.src_eq.trans (hxk _)) c'.tgt_eq)
        (hyk _) rfl).of_edge_eq_of_eq (hxk _).symm rfl
  let e'' : Edge (act.app _ z) (U.hom.app _ (P.app _ (J.app _ z))) :=
    Edge.mk e'.edge (e'.src_eq.trans (hxk z)) (e'.tgt_eq.trans (congrArg _ (hyk z)))
  have hu'' : IsUniversalArrow U.hom e'' :=
    (hu.of_edge_eq_of_eq (hxk z) (e' := Edge.mk e'.edge (e'.src_eq.trans (hxk z)) e'.tgt_eq)
      rfl).of_edge_eq (hyk z).symm rfl
  exact hu''.congr_homMk ((hcomp z a b e'' hae hbe rfl).symm.trans habe)

end InfinityCat.pairingPairs.IsTensor
