/-
The sewing laws of field theories with values in Hamiltonian algebras.
-/
import Canon.AlgebraicGeometry.Hamiltonian.FieldTheory
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.ReducedComposite
import Canon.Lemmas.Bordism.Dagger
import Canon.Lemmas.Bordism.PantsAssoc
import Canon.Lemmas.Bordism.PantsComm
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Assembly.Interface
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Chain
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.CotangentUnit

/-!
# Sewing laws of field theories

What follows from the axioms of a field theory with values in Hamiltonian algebras and the
relations between the elementary bordisms.

## Main results

* `HamiltonianAlgebra.IsMonoidalAssignment.pants_symm`: the value of the sphere with three
  incoming circles is symmetric.
* `HamiltonianAlgebra.IsMonoidalAssignment.exists_cotangent_rightUnitor_inv`: the cylinder read
  as a bordism from the circle to its union with the empty manifold goes to `T*G`.
* `HamiltonianAlgebra.IsReducedFieldTheory.isReduced`: values through reduced loci are reduced.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory BordismB BordismB.ClosedOrientedManifold
open GarsideBaxter.MooreTachikawa

namespace BordismB

/-- Exchanging the first two of three circles does not change the sphere with three holes. -/
theorem swapFirst_comp_threeIncoming :
    Hom.ofDiffeo (sumCongr (sumComm circle circle) (Diffeomorph.refl (𝓡 1) circle.carrier ∞))
        (preserves_sumCongr (preserves_sumComm circle circle) (preserves_refl circle)) ≫
      threeIncoming = threeIncoming := by
  rw [← Hom.ofDiffeo_tensor_ofDiffeo (sumComm circle circle) (preserves_sumComm circle circle)
    (Diffeomorph.refl (𝓡 1) circle.carrier ∞) (preserves_refl circle)]
  change ((β_ circle circle).hom ▷ circle) ≫
    ((((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ circle) ≫
      (Hom.mk pants : circle ⊗ circle ⟶ circle)) ≫ Hom.mk cap) = _
  rw [← Category.assoc, ← comp_whiskerRight_assoc, braiding_hom_comp_mk_pants]
  rfl

/-- The exchange of the last two of three circles. -/
abbrev swapLastCircles :
    ((circle.sum circle).sum circle).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      ((circle.sum circle).sum circle).carrier :=
  ((sumAssoc circle circle circle).trans
    (sumCongr (Diffeomorph.refl (𝓡 1) circle.carrier ∞) (sumComm circle circle))).trans
      (sumAssoc circle circle circle).symm

/-- The exchange of the last two circles preserves orientation. -/
theorem preserves_swapLastCircles :
    ((circle.sum circle).sum circle).orientation.Preserves
      ((circle.sum circle).sum circle).orientation swapLastCircles :=
  preserves_trans (preserves_trans (preserves_sumAssoc circle circle circle)
    (preserves_sumCongr (preserves_refl circle) (preserves_sumComm circle circle)))
    (preserves_sumAssoc circle circle circle).diffeomorph_symm

/-- Exchanging the last two of three circles does not change the sphere with three holes. -/
theorem swapLastCircles_comp_threeIncoming :
    Hom.ofDiffeo swapLastCircles preserves_swapLastCircles ≫ threeIncoming = threeIncoming := by
  have h : Hom.ofDiffeo swapLastCircles preserves_swapLastCircles = (α_ circle circle circle).hom ≫
      (circle ◁ (β_ circle circle).hom) ≫ (α_ circle circle circle).inv := by
    have hl : (circle ◁ (β_ circle circle).hom) =
        Hom.ofDiffeo (sumCongr (Diffeomorph.refl (𝓡 1) circle.carrier ∞) (sumComm circle circle))
          (preserves_sumCongr (preserves_refl circle) (preserves_sumComm circle circle)) :=
      Hom.ofDiffeo_tensor_ofDiffeo (Diffeomorph.refl (𝓡 1) circle.carrier ∞)
        (preserves_refl circle) (sumComm circle circle) (preserves_sumComm circle circle)
    rw [hl, ← Category.assoc]
    exact ((congrArg₂ Hom.comp (Hom.ofDiffeo_comp_ofDiffeo _ _ _ _) rfl).trans
        (Hom.ofDiffeo_comp_ofDiffeo _ _ _ _)).symm
  rw [h]
  change ((α_ circle circle circle).hom ≫ (circle ◁ (β_ circle circle).hom) ≫
      (α_ circle circle circle).inv) ≫
    ((((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ circle) ≫
      (Hom.mk pants : circle ⊗ circle ⟶ circle)) ≫ Hom.mk cap) =
    ((((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ circle) ≫
      (Hom.mk pants : circle ⊗ circle ⟶ circle)) ≫ Hom.mk cap)
  rw [mk_pants_whiskerRight_comp_mk_pants]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, braiding_hom_comp_mk_pants]

/-- The sphere with three holes with the last two circles joined first. -/
theorem threeIncoming_eq_rightBracketing :
    threeIncoming = Hom.comp
      (Hom.ofDiffeo (sumAssoc circle circle circle) (preserves_sumAssoc circle circle circle))
      (Hom.comp (Hom.tensor (𝟙 circle) (Hom.mk pants))
        (Hom.comp (Hom.mk pants) (Hom.mk BordismB.cap))) := by
  change ((((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ circle) ≫
      (Hom.mk pants : circle ⊗ circle ⟶ circle)) ≫ Hom.mk cap) =
    (α_ circle circle circle).hom ≫ (circle ◁ (Hom.mk pants : circle ⊗ circle ⟶ circle)) ≫
      (Hom.mk pants : circle ⊗ circle ⟶ circle) ≫ Hom.mk cap
  rw [mk_pants_whiskerRight_comp_mk_pants]
  simp only [Category.assoc]

end BordismB

namespace HamiltonianAlgebra

variable {G : ComplexAlgebraicGroup}
  {Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
    HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G}
  {dual : Prop}

/-- A factor of a product may be replaced by an isomorphic one. -/
theorem IsProduct.congr_right {ι κ μ : Type} {K : μ → ComplexAlgebraicGroup} {p : ι → μ}
    {q : κ → μ} {X : HamiltonianAlgebra fun i ↦ K (p i)}
    {Y Y' : HamiltonianAlgebra fun j ↦ K (q j)} {P : HamiltonianAlgebra K}
    (h : X.IsProduct Y P) (hY : Y.Isomorphic Y') : X.IsProduct Y' P := by
  obtain ⟨hb, e, he, hl, hr, hml, hmr⟩ := isProduct_iff.1 h
  obtain ⟨f, hf, hact, hmom⟩ := isomorphic_iff.1 (isomorphic_symm hY)
  let F := Algebra.TensorProduct.congr (AlgEquiv.refl : X.carrier ≃ₐ[ℂ] X.carrier) f
  refine isProduct_iff.2 ⟨hb, F.trans e, fun u v ↦ ?_, fun i g a b ↦ ?_, fun j g a b ↦ ?_,
    fun i ξ ↦ ?_, fun j ξ ↦ ?_⟩
  · show e (F _) = _
    have hF : F ((X.poisson.tensorProduct Y'.poisson).bracket u v) =
        (X.poisson.tensorProduct Y.poisson).bracket (F u) (F v) := by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
      | tmul a b =>
        induction v using TensorProduct.induction_on with
        | zero => simp
        | add v v' hv hv' => simp only [map_add, hv, hv']
        | tmul c d =>
          simp [F, PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul, hf]
    rw [hF]
    exact he _ _
  · exact hl i g a (f b)
  · show e (a ⊗ₜ f _) = _
    rw [hact]
    exact hr j g a (f b)
  · show e (_ ⊗ₜ f 1) = _
    rw [map_one]
    exact hml i ξ
  · show e ((1 : X.carrier) ⊗ₜ f _) = _
    rw [hmom]
    exact hmr j ξ

/-- A product with a point is the other factor. -/
theorem IsProduct.isomorphic_of_point {ι κ μ : Type} [IsEmpty κ] {p : ι ≃ μ} {q : κ → μ}
    {X : HamiltonianAlgebra fun _ : ι ↦ G} {Y : HamiltonianAlgebra fun _ : κ ↦ G}
    {P : HamiltonianAlgebra fun _ : μ ↦ G}
    (h : IsProduct (K := fun _ ↦ G) (p := p) (q := q) X Y P)
    (hY : Function.Bijective (algebraMap ℂ Y.carrier)) : X.Isomorphic (P.reindex p) := by
  obtain ⟨-, e, he, hl, -, hml, -⟩ := isProduct_iff.1 h
  let s : X.carrier ≃ₐ[ℂ] X.carrier ⊗[ℂ] Y.carrier :=
    (Algebra.TensorProduct.rid ℂ ℂ X.carrier).symm.trans (Algebra.TensorProduct.congr
      AlgEquiv.refl (AlgEquiv.ofBijective (Algebra.ofId ℂ Y.carrier) hY))
  have hs : ∀ x, s x = x ⊗ₜ 1 := fun x ↦ by
    simp [s, Algebra.TensorProduct.rid_symm_apply]
  refine isomorphic_iff.2 ⟨s.trans e, fun a b ↦ ?_, fun i g a ↦ ?_, fun i ξ ↦ ?_⟩
  · show e (s _) = P.poisson.bracket (e (s a)) (e (s b))
    rw [hs, hs, hs, ← he]
    congr 1
    have h1 : Y.poisson.bracket 1 1 = 0 := Y.poisson.bracket_self 1
    simp [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul, h1]
  · show e (s _) = (P.action (p i)).act g (e (s a))
    rw [hs, hs]
    exact hl i g a 1
  · show e (s _) = (P.action (p i)).comoment ξ
    rw [hs]
    exact hml i ξ

/-- An algebra that does not change when neighbouring factors are exchanged does not change under
any permutation of them. -/
theorem isomorphic_reindex_of_swap {n : ℕ} {X : HamiltonianAlgebra fun _ : Fin (n + 1) ↦ G}
    (h : ∀ i : Fin n, X.Isomorphic (X.reindex (Equiv.swap i.castSucc i.succ)))
    (σ : Equiv.Perm (Fin (n + 1))) : X.Isomorphic (X.reindex σ) := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n ↦ Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top σ
  induction hσ using Submonoid.closure_induction with
  | mem σ hσ =>
    obtain ⟨i, rfl⟩ := hσ
    exact h i
  | one => exact reindex_refl X
  | mul σ τ _ _ hσ hτ =>
    exact isomorphic_trans hτ (isomorphic_trans (isomorphic_reindex hσ τ) (reindex_reindex _ _ _))

namespace IsMonoidalAssignment

/-- The factors of the value of a bordism are permuted as its incoming circles are by a
diffeomorphism that does not change the bordism. -/
theorem isomorphic_reindex_of_ofDiffeo_comp (hZ : IsMonoidalAssignment Z dual) {ι : Type}
    {M N : ClosedOrientedManifold 1} {g : M ⟶ N}
    {e : ι ≃ ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier}
    {W : HamiltonianAlgebra fun _ : ι ↦ G} (hW : W.IsIsomorphicAlong (Z g) e)
    (d : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier) (hd : M.orientation.Preserves M.orientation d)
    (h : Hom.ofDiffeo d hd ≫ g = g) (σ : Equiv.Perm ι)
    (hσ : ∀ i, ((componentsCongr d).sumCongr (Equiv.refl _)) (e i) = e (σ i)) :
    W.Isomorphic (W.reindex σ) := by
  have h1 := hZ.2.2.2.1 d hd g
  rw [h] at h1
  have hW' : W.Isomorphic ((Z g).reindex e) := hW
  refine isomorphic_trans hW' (isomorphic_trans (isomorphic_reindex h1 e)
    (isomorphic_trans (reindex_reindex _ _ _) ?_))
  rw [show e.trans ((componentsCongr d).sumCongr (Equiv.refl _)) = σ.trans e from Equiv.ext hσ]
  exact isomorphic_symm (isomorphic_trans (isomorphic_reindex hW' σ) (reindex_reindex _ _ _))

/-- The value of a sphere with three incoming circles is symmetric in them. -/
theorem pants_symm (hZ : IsMonoidalAssignment Z dual) {W : HamiltonianAlgebra fun _ : Fin 3 ↦ G}
    (hW : IsPantsValue Z W) (σ : Equiv.Perm (Fin 3)) : W.Isomorphic (W.reindex σ) := by
  refine isomorphic_reindex_of_swap (fun i ↦ ?_) σ
  fin_cases i
  · exact hZ.isomorphic_reindex_of_ofDiffeo_comp hW _ _ swapFirst_comp_threeIncoming _ fun i ↦ by
      fin_cases i <;> rfl
  · exact hZ.isomorphic_reindex_of_ofDiffeo_comp hW _ _ swapLastCircles_comp_threeIncoming _
      fun i ↦ by fin_cases i <;> rfl

/-- The cylinder, read as a bordism from the circle to its union with the empty manifold, goes to
the cotangent bundle. -/
theorem exists_cotangent_rightUnitor_inv (hZ : IsMonoidalAssignment Z dual) :
    ∃ e : Unit ⊕ Unit ≃ ConnectedComponents circle.carrier ⊕
        ConnectedComponents (circle.sum (ClosedOrientedManifold.empty 1)).carrier,
      e (.inl ()) = .inl (circleComponent ()) ∧
        e (.inr ()) =
          .inr (componentsInl circle (ClosedOrientedManifold.empty 1) (circleComponent ())) ∧
        ((Z (Hom.ofDiffeo (sumEmpty circle).symm
          (preserves_sumEmpty circle).diffeomorph_symm)).reindex e).split.IsCotangent := by
  obtain ⟨hT, hE, hprod, hrel, -⟩ := hZ
  set f := sumEmpty circle
  have h1 := hrel f (preserves_sumEmpty circle)
    (Hom.ofDiffeo f.symm (preserves_sumEmpty circle).diffeomorph_symm)
  rw [show Hom.ofDiffeo f (preserves_sumEmpty circle) ≫
      Hom.ofDiffeo f.symm (preserves_sumEmpty circle).diffeomorph_symm =
        𝟙 (circle.sum (ClosedOrientedManifold.empty 1)) from (ρ_ circle).hom_inv_id] at h1
  have h2 := hprod (𝟙 circle) (𝟙 (ClosedOrientedManifold.empty 1))
  rw [show Hom.tensor (𝟙 circle) (𝟙 (ClosedOrientedManifold.empty 1)) =
      𝟙 (circle.sum (ClosedOrientedManifold.empty 1)) from Hom.id_tensor_id _ _] at h2
  have := isEmpty_components_empty 1
  have hp : Function.Bijective
      (componentsInl circle (ClosedOrientedManifold.empty 1)) := by
    have hb := (ConnectedComponents.equivSum circle.carrier
      (ClosedOrientedManifold.empty 1).carrier).symm.bijective.comp
        (Equiv.sumEmpty (ConnectedComponents circle.carrier)
          (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier)).symm.bijective
    exact hb
  let P := (Equiv.ofBijective _ hp).sumCongr (Equiv.ofBijective _ hp)
  refine ⟨cylinderEnds.trans (P.trans ((componentsCongr f).sumCongr (Equiv.refl _))), rfl, rfl,
    isCotangent_split_of_isomorphic ?_ (isCotangentValue_iff.1 hT)⟩
  refine isomorphic_trans (isomorphic_reindex (IsProduct.isomorphic_of_point (p := P) h2 hE) _)
    (isomorphic_trans (reindex_reindex _ _ _) (isomorphic_trans (isomorphic_reindex h1 _)
      (reindex_reindex _ _ _)))

end IsMonoidalAssignment

/-- Values of a theory through reduced loci are reduced, each being glued to an identity. -/
theorem IsReducedFieldTheory.isReduced (hZ : IsReducedFieldTheory Z dual)
    {M N : ClosedOrientedManifold 1} (f : M ⟶ N) : IsReduced (Z f).carrier := by
  have h := hZ.2 f (𝟙 N)
  rw [Category.comp_id] at h
  obtain ⟨π, hπ, hker, -⟩ := h
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hπ x
  obtain ⟨n, hn⟩ := hx
  refine (hker z).2 ?_
  have hz : π (z ^ n) = 0 := by rw [map_pow]; exact hn
  have := (hker (z ^ n)).1 hz
  rw [SubmonoidClass.coe_pow] at this
  exact (Ideal.radical_isRadical _).radical.le ⟨n, this⟩

/-- An isomorphism along a bijection, read the other way. -/
theorem IsIsomorphicAlong.isomorphic_reindex_symm {α β : Type}
    {X : HamiltonianAlgebra fun _ : α ↦ G} {Y : HamiltonianAlgebra fun _ : β ↦ G} {e : α ≃ β}
    (h : X.IsIsomorphicAlong Y e) : (X.reindex e.symm).Isomorphic Y := by
  refine isomorphic_trans (isomorphic_reindex h e.symm)
    (isomorphic_trans (reindex_reindex _ _ _) ?_)
  rw [Equiv.symm_trans_self]
  exact isomorphic_symm (reindex_refl _)

/-- The capping law: the value of the reversed pair of pants, composed with the product of `T*G`
and the value of the disc out of the circle, is `T*G`. -/
theorem IsReducedFieldTheory.capping (hZ : IsReducedFieldTheory Z dual)
    {U : HamiltonianAlgebra fun _ : Unit ↦ G} (hU : IsCapValue Z U) :
    ∃ (X : HamiltonianAlgebra fun _ : ConnectedComponents (circle.sum circle).carrier ⊕
          ConnectedComponents (circle.sum (ClosedOrientedManifold.empty 1)).carrier ↦ G)
      (T : HamiltonianAlgebra fun _ : ConnectedComponents circle.carrier ⊕
          ConnectedComponents (circle.sum (ClosedOrientedManifold.empty 1)).carrier ↦ G)
      (e : Unit ⊕ Unit ≃ ConnectedComponents circle.carrier ⊕
          ConnectedComponents (circle.sum (ClosedOrientedManifold.empty 1)).carrier),
      IsProduct (K := fun _ ↦ G)
          (p := Sum.map (componentsInl circle circle)
            (componentsInl circle (ClosedOrientedManifold.empty 1)))
          (q := Sum.map (componentsInr circle circle)
            (componentsInr circle (ClosedOrientedManifold.empty 1)))
          (Z (𝟙 circle)) (U.reindex capEnd.symm) X ∧
        IsReducedComposite (Z (Hom.mk copants)).split X.split T.split ∧
        e (.inl ()) = .inl (circleComponent ()) ∧ (T.reindex e).split.IsCotangent := by
  obtain ⟨e, he, -, hT⟩ := hZ.1.exists_cotangent_rightUnitor_inv
  refine ⟨Z (Hom.tensor (𝟙 circle) (Hom.mk cap)), _, e,
    (hZ.1.2.2.1 (𝟙 circle) (Hom.mk cap)).congr_right
      (isomorphic_symm hU.isomorphic_reindex_symm), ?_, he, hT⟩
  exact Eq.mp
    (congrArg (fun f ↦ IsReducedComposite (Z (Hom.mk copants)).split
      (Z (Hom.tensor (𝟙 circle) (Hom.mk cap))).split (Z f).split)
      mk_copants_comp_whiskerLeft_mk_cap)
    ((isReducedFieldTheory_iff.1 hZ).2 (Hom.mk copants) (Hom.tensor (𝟙 circle) (Hom.mk cap)))

/-- The value of the disc out of the circle is that of the disc into the circle with its leg
turned round by the pair of pants followed by the disc. -/
theorem IsReducedFieldTheory.cap_of_disc (hZ : IsReducedFieldTheory Z dual)
    {D U : HamiltonianAlgebra fun _ : Unit ↦ G} 
    (hD : D.IsIsomorphicAlong (Z (Hom.mk disc)) discBoundary) (hU : IsCapValue Z U) :
    ∃ (X : HamiltonianAlgebra fun _ :
          ConnectedComponents (circle.sum (ClosedOrientedManifold.empty 1)).carrier ⊕
            ConnectedComponents (circle.sum circle).carrier ↦ G)
      (T : HamiltonianAlgebra fun _ :
          ConnectedComponents (circle.sum (ClosedOrientedManifold.empty 1)).carrier ⊕
            ConnectedComponents (ClosedOrientedManifold.empty 1).carrier ↦ G)
      (e : Unit ≃ ConnectedComponents (circle.sum (ClosedOrientedManifold.empty 1)).carrier ⊕
            ConnectedComponents (ClosedOrientedManifold.empty 1).carrier),
      IsProduct (K := fun _ ↦ G)
          (p := Sum.map (componentsInl circle (ClosedOrientedManifold.empty 1))
            (componentsInl circle circle))
          (q := Sum.map (componentsInr circle (ClosedOrientedManifold.empty 1))
            (componentsInr circle circle))
          (Z (𝟙 circle)) (D.reindex discBoundary.symm) X ∧
        IsReducedComposite X.split (Z (Hom.mk pants ≫ Hom.mk cap)).split T.split ∧
        U.IsIsomorphicAlong T e := by
  have hrel := hZ.1.2.2.2.1 (sumEmpty circle) (preserves_sumEmpty circle) (Hom.mk cap)
  set r := (componentsCongr (sumEmpty circle)).sumCongr
    (Equiv.refl (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier))
  refine ⟨Z (Hom.tensor (𝟙 circle) (Hom.mk disc)), _, capEnd.trans r.symm,
    (hZ.1.2.2.1 (𝟙 circle) (Hom.mk disc)).congr_right
      (isomorphic_symm hD.isomorphic_reindex_symm),
    (isReducedFieldTheory_iff.1 hZ).2 _ _, ?_⟩
  have heq : Hom.comp (Hom.tensor (𝟙 circle) (Hom.mk disc))
      (Hom.comp (Hom.mk pants) (Hom.mk BordismB.cap)) =
        Hom.comp (Hom.ofDiffeo (sumEmpty circle) (preserves_sumEmpty circle))
          (Hom.mk BordismB.cap) :=
    (Hom.comp_assoc _ _ _).symm.trans
      (congrArg₂ Hom.comp whiskerLeft_mk_disc_comp_mk_pants rfl)
  refine Eq.mpr (congrArg (fun f ↦ U.IsIsomorphicAlong (Z f) (capEnd.trans r.symm)) heq) ?_
  refine isomorphic_trans hU (isomorphic_symm ?_)
  refine isomorphic_trans (isomorphic_reindex hrel _) (isomorphic_trans (reindex_reindex _ _ _) ?_)
  rw [Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]
  exact isomorphic_iff.2 ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Where all moment fibres are reduced, gluing through them is gluing through their reductions. -/
theorem isFieldTheory_iff_isReducedFieldTheory
    (h : ∀ {M N P : ClosedOrientedManifold 1} (f : M ⟶ N) (g : N ⟶ P),
      (momentIdeal (Z f).split (Z g).split).IsRadical) :
    IsFieldTheory Z dual ↔ IsReducedFieldTheory Z dual := by
  rw [isFieldTheory_iff, isReducedFieldTheory_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun M ↦ forall_congr' fun N ↦ forall_congr' fun P ↦
    forall_congr' fun f ↦ forall_congr' fun g ↦ ?_
  exact (isReducedComposite_iff_isComposite (h f g) _).symm

end HamiltonianAlgebra

end
