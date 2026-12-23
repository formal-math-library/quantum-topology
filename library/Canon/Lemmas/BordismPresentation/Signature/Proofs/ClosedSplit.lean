/-
Closed pieces of a 2-cell of a componentwise-signature bordism bicategory.
-/
import Canon.Bordism.SignatureBicategory
import Canon.Lemmas.BordismPresentation.Signature.Reached
import Canon.Lemmas.BordismPresentation.Signature.Shift.Split
import Canon.Lemmas.BordismPresentation.Signature.UnitObject
import Canon.Lemmas.BordismPresentation.Signature.WeightSummand

/-!
# Closed pieces are determined up to a permutation

In a componentwise-signature bordism bicategory let a 2-cell with reached bordism be tensored
with a composite of endomorphisms of the unit with connected bordisms.  Where signatures
determine the classes, two such products with factors over the same classes are equal only if
the reached cells are equal and the others agree up to a permutation of equal classes.

## Main results

* `BordismPresentation.Signature.exists_isWeightSummand_prod`: the pieces of a composite.
* `BordismPresentation.Signature.eq_and_exists_perm_of_tensor_eq`: uniqueness of the pieces.
* `BordismPresentation.Signature.isClosedSplit_of_weightsDetermine`: `IsClosedSplit` in a model.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace CategoryTheory Bicategory BordismB BordismB.CSig

noncomputable section

namespace BordismPresentation.Signature

variable (B : Bordism.ComponentwiseSignatureBordismBicategory)

/-- The identity of the unit has no point. -/
theorem isEmpty_id_unit :
    IsEmpty (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit)).bordism.carrier ∧
      IsEmpty (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit)).bounding.carrier := by
  obtain ⟨-, c, e, -⟩ := B.bicategoryCells.hom_id B.toSymMonBicat.monoidal.tensorUnit.unit
  exact ⟨⟨fun p => (isEmpty_manifold_unit B).false (c.symm p).2⟩,
    ⟨fun p => (isEmpty_bounding_unit B).false (e.symm p).2⟩⟩

/-- A bordism between identities of the unit has no boundary. -/
theorem boundary_eq_empty_of_unit (X : TwoBordism
    (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit)).bordism
    (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit)).bordism) :
    ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary X.carrier = ∅ := by
  have := (isEmpty_id_unit B).1
  have := isEmpty_manifold_unit B
  rw [X.boundary_eq]
  refine eq_empty_of_forall_notMem fun q => ?_
  rintro ((⟨p, -, -⟩ | ⟨p, -, -⟩) | (⟨p, -, -⟩ | ⟨p, -, -⟩))
  exacts [isEmptyElim p.2, isEmptyElim p.2, isEmptyElim p.2.2, isEmptyElim p.2.2]

variable {B}

/-- Representatives of endomorphisms of the unit whose bordisms are diffeomorphic have one class
of bordisms, and one class if their parts have equal signatures. -/
theorem equiv_and_isRelated_of_unit
    {x y : TwoHom (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))
      (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))}
    (G : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y.bordism.carrier) (hG : x.bordism.orientation.Preserves y.bordism.orientation G)
    (hsig : ∀ (U : Opens x.bounding.carrier) (U' : Opens y.bounding.carrier),
      IsClosed (U : Set x.bounding.carrier) → IsClosed (U' : Set y.bounding.carrier) →
      (∀ p, bordismPoint x p ∈ U ↔ bordismPoint y (G p) ∈ U') →
      ∀ s, Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens U) s ↔
        Manifold.IsSignature 1 (y.bounding.orientation.restrictOpens U') s) :
    x.bordism.Equiv y.bordism ∧ IsRelated x y := by
  have := (isEmpty_id_unit B).1
  have := isEmpty_manifold_unit B
  exact ⟨⟨G, hG, 1, one_pos, fun p => isEmptyElim p.2, fun p => isEmptyElim p.2,
      fun p => isEmptyElim p.2.2, fun p => isEmptyElim p.2.2⟩,
    G, ⟨hG, 1, one_pos, fun p => isEmptyElim p.2, fun p => isEmptyElim p.2,
      fun p => isEmptyElim p.2.2, fun p => isEmptyElim p.2.2⟩, hsig⟩

/-- The representatives of a composite of endomorphisms of the unit have the factors as weight
summands, and nothing else. -/
theorem exists_isWeightSummand_prod :
    ∀ {k : ℕ} (β : Fin k → End (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))
      (y : Fin k → TwoHom (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))
        (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))),
      (∀ i, TwoClass.mk (y i) = B.hom₂ (β i)) → ∀ w, TwoClass.mk w = B.hom₂ (List.ofFn β).prod →
      ∃ J : ∀ i, (y i).bordism.carrier → w.bordism.carrier,
        (∀ i, IsWeightSummand (y i) w (J i)) ∧ Pairwise (Disjoint on fun i => range (J i)) ∧
          ∀ p, ∃ i, p ∈ range (J i)
  | 0, β, y, _, w, hw => by
    have hc := congrArg TwoClass.bordismClass hw
    rw [List.ofFn_zero, List.prod_nil] at hc
    obtain ⟨ψ, -⟩ := TwoBordism.Class.mk_eq_mk_iff.1
      (hc.trans (B.cells.hom₂_id (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit)))
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun p => ?_⟩
    exact (isEmpty_id_unit B).1.elim (ψ p).2
  | k + 1, β, y, hy, w, hw => by
    have := (isEmpty_id_unit B).1
    have := (isEmpty_id_unit B).2
    rw [List.ofFn_succ, List.prod_cons] at hw
    obtain ⟨x, v, z, hx, hv, hz, hg⟩ :=
      B.bicategoryCells.isVComp (List.ofFn fun i => β i.succ).prod (β 0)
    obtain ⟨j₁, j₂, h₁, h₂, hc⟩ := exists_isWeightSummand_of_isVerticalGluing hg
    obtain ⟨J, hJ, hJd, hJc⟩ :=
      exists_isWeightSummand_prod (fun i => β i.succ) (fun i => y i.succ) (fun i => hy _) x hx
    obtain ⟨χ, hχ, hχs⟩ := isRelated_of_mk_eq_mk ((hy 0).trans hv.symm)
    obtain ⟨ψ, hψ, hψs⟩ := isRelated_of_mk_eq_mk (hz.trans hw.symm)
    have h0 : IsWeightSummand (y 0) (y 0) id :=
      isWeightSummand_of_embedding injective_id
        (fun p => (Diffeomorph.refl _ _ _).isLocalDiffeomorph p)
        (Manifold.Orientation.Preserves.id _) injective_id
        (fun p => (Diffeomorph.refl _ _ _).isLocalDiffeomorph p)
        (Manifold.Orientation.Preserves.id _) (fun _ => rfl) fun q hq => (hq ⟨q, rfl⟩).elim
    refine ⟨Fin.cases (⇑ψ ∘ j₂ ∘ ⇑χ) fun i => ⇑ψ ∘ j₁ ∘ J i, Fin.cases
      (((h0.map hχ hχs).trans h₂).map hψ hψs) (fun i => ((hJ i).trans h₁).map hψ hψs),
      ?_, fun p => ?_⟩
    · refine fun a b hab => ?_
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => exact absurd rfl hab
        | succ b =>
          refine disjoint_left.2 ?_
          rintro _ ⟨a, rfl⟩ ⟨c, hc'⟩
          exact disjoint_left.1 hc.disjoint ⟨_, ψ.injective hc'⟩ ⟨χ a, rfl⟩
      | succ a =>
        induction b using Fin.cases with
        | zero =>
          refine disjoint_left.2 ?_
          rintro _ ⟨c, rfl⟩ ⟨a, ha⟩
          exact disjoint_left.1 hc.disjoint ⟨J _ c, rfl⟩ ⟨χ a, ψ.injective ha⟩
        | succ b =>
          refine disjoint_left.2 ?_
          rintro _ ⟨c, rfl⟩ ⟨d, hd⟩
          exact disjoint_left.1 (hJd fun e => hab (congrArg Fin.succ e)) ⟨c, rfl⟩
            ⟨d, h₁.injective (ψ.injective hd)⟩
    · obtain ⟨q, rfl⟩ := ψ.surjective p
      rcases hc.sup_eq_top.ge (mem_univ q) with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · obtain ⟨i, c, rfl⟩ := hJc a
        exact ⟨i.succ, c, rfl⟩
      · obtain ⟨c, rfl⟩ := χ.surjective a
        exact ⟨0, c, rfl⟩

/-- Connected pieces of two decompositions correspond under a bijection. -/
theorem exists_perm_of_decompositions {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z']
    (ψ : Z ≃ₜ Z') {k : ℕ} {R : Fin k → Set Z} {R' : Fin k → Set Z'}
    (hd : Pairwise (Disjoint on R)) (hd' : Pairwise (Disjoint on R'))
    (hR : ∀ i, IsPreconnected (R i) ∧ (R i).Nonempty)
    (hR' : ∀ i, IsPreconnected (R' i) ∧ (R' i).Nonempty) (hc : ∀ i, IsClopen (R i))
    (hc' : ∀ i, IsClopen (R' i)) (hcover : ∀ i, ψ '' R i ⊆ ⋃ j, R' j)
    (hcover' : ∀ j, ψ ⁻¹' R' j ⊆ ⋃ i, R i) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i, ψ '' R i = R' (σ i) := by
  have hsub : ∀ i, ∃ j, ψ '' R i ⊆ R' j := fun i => by
    obtain ⟨p, hp⟩ := (hR i).2
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover i (mem_image_of_mem ψ hp))
    exact ⟨j, ((hR i).1.image ψ ψ.continuous.continuousOn).subset_isClopen (hc' j)
      ⟨ψ p, mem_image_of_mem ψ hp, hj⟩⟩
  have hsub' : ∀ j, ∃ i, ψ ⁻¹' R' j ⊆ R i := fun j => by
    obtain ⟨p, hp⟩ := (hR' j).2
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover' j (show ψ.symm p ∈ ψ ⁻¹' R' j by simpa))
    refine ⟨i, ?_⟩
    rw [← ψ.image_symm]
    exact ((hR' j).1.image ψ.symm ψ.symm.continuous.continuousOn).subset_isClopen (hc i)
      ⟨ψ.symm p, mem_image_of_mem _ hp, hi⟩
  choose σ hσ using hsub
  choose τ hτ using hsub'
  have hτσ : ∀ i, τ (σ i) = i := fun i => by
    obtain ⟨p, hp⟩ := (hR i).2
    by_contra h
    exact disjoint_left.1 (hd h) (hτ (σ i) (hσ i (mem_image_of_mem ψ hp))) hp
  have hστ : ∀ j, σ (τ j) = j := fun j => by
    obtain ⟨p, hp⟩ := (hR' j).2
    by_contra h
    exact disjoint_left.1 (hd' h)
      (hσ (τ j) ⟨ψ.symm p, hτ j (show ψ.symm p ∈ ψ ⁻¹' R' j by simpa), ψ.apply_symm_apply p⟩) hp
  refine ⟨⟨σ, τ, hτσ, hστ⟩, fun i => (hσ i).antisymm fun p hp => ?_⟩
  have := hτ (σ i) (show ψ.symm p ∈ ψ ⁻¹' R' (σ i) by simpa)
  rw [hτσ] at this
  exact ⟨_, this, ψ.apply_symm_apply p⟩

/-- A map of bordisms takes a reached summand into the summand beside which everything is
closed. -/
theorem mem_range_of_isReached {A₁ A₂ A₃ A₄ : Obj} {f₁ g₁ : CSig.Hom A₁ A₂}
    {h h' : CSig.Hom A₃ A₄} {x x' : TwoHom f₁ g₁}
    {w' : TwoHom (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))
      (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))} {z z' : TwoHom h h'}
    {j₁ : x.bordism.carrier → z.bordism.carrier} {j₁' : x'.bordism.carrier → z'.bordism.carrier}
    {j₂' : w'.bordism.carrier → z'.bordism.carrier}
    (φ : z.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      z'.bordism.carrier) (hX : IsReached x.bordism) (hx : IsWeightSummand x z j₁)
    (hx' : IsWeightSummand x' z' j₁') (hw' : IsWeightSummand w' z' j₂')
    (hc : IsCompl (range j₁') (range j₂')) (p : x.bordism.carrier) : φ (j₁ p) ∈ range j₁' := by
  obtain ⟨q, hq, hqp⟩ := hX p
  have hb := ((φ.isLocalDiffeomorph (j₁ q)).isBoundaryPoint_iff (by simp)).1
    (((hx.isLocalDiffeomorph q).isBoundaryPoint_iff (by simp)).1 hq)
  have hmem : φ (j₁ q) ∈ range j₁' := by
    refine (hc.sup_eq_top.ge (mem_univ _)).resolve_right ?_
    rintro ⟨a, ha⟩
    have := ((hw'.isLocalDiffeomorph a).isBoundaryPoint_iff (by simp)).2 (ha ▸ hb)
    exact ((boundary_eq_empty_of_unit B w'.bordism).le this).elim
  exact (isPreconnected_connectedComponent.image _
    (φ.continuous.comp hx.isLocalDiffeomorph.contMDiff.continuous).continuousOn).subset_isClopen
    ⟨(isCompact_range hx'.isLocalDiffeomorph.contMDiff.continuous).isClosed,
      hx'.isLocalDiffeomorph.isOpenMap.isOpen_range⟩
    ⟨_, mem_image_of_mem _ hqp, hmem⟩ (mem_image_of_mem _ _root_.mem_connectedComponent)

variable {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b}

/-- **Closed pieces are determined up to a permutation of equal classes.** -/
theorem eq_and_exists_perm_of_tensor_eq (hdet : WeightsDetermine (B.obj a) (B.obj b))
    (hdet₁ : WeightsDetermine (B.obj B.toSymMonBicat.monoidal.tensorUnit.unit)
      (B.obj B.toSymMonBicat.monoidal.tensorUnit.unit))
    {α α' : f ⟶ g} {k : ℕ} {β β' : Fin k → End (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit)}
    (hα : (B.hom₂ α).bordismClass = (B.hom₂ α').bordismClass)
    (hβ : ∀ i, (B.hom₂ (β i)).bordismClass = (B.hom₂ (β' i)).bordismClass)
    (hreach : ∃ X, TwoBordism.Class.mk X = (B.hom₂ α).bordismClass ∧ IsReached X)
    (hconn : ∀ i, ∃ X : TwoBordism _ _,
      TwoBordism.Class.mk X = (B.hom₂ (β i)).bordismClass ∧ ConnectedSpace X.carrier)
    (h : tensorMap₂ B.toSymMonBicat.monoidal.tensor α (List.ofFn β).prod =
      tensorMap₂ B.toSymMonBicat.monoidal.tensor α' (List.ofFn β').prod) :
    α = α' ∧ ∃ σ : Equiv.Perm (Fin k), ∀ i,
      (B.hom₂ (β (σ i))).bordismClass = (B.hom₂ (β i)).bordismClass ∧ β' i = β (σ i) := by
  obtain ⟨x, w, z, hx, hw, hz, j₁, j₂, i₁, i₂, hu⟩ :=
    B.isTensorUnion.2 α (List.ofFn β).prod
  obtain ⟨x', w', z', hx', hw', hz', j₁', j₂', i₁', i₂', hu'⟩ :=
    B.isTensorUnion.2 α' (List.ofFn β').prod
  obtain ⟨ψ, hψ, hψs⟩ := isRelated_of_mk_eq_mk (hz.trans ((congrArg B.hom₂ h).trans hz'.symm))
  obtain ⟨hxz, hwz⟩ := isWeightSummand_of_isDisjointUnion hu
  obtain ⟨hxz', hwz'⟩ := isWeightSummand_of_isDisjointUnion hu'
  obtain ⟨W, hW, hWr⟩ := hreach
  have hX : IsReached x.bordism := (TwoBordism.Class.mk_eq_mk_iff.1
    (hW.trans (congrArg TwoClass.bordismClass hx).symm)).isReached hWr
  have hX' : IsReached x'.bordism := (TwoBordism.Class.mk_eq_mk_iff.1
    (hW.trans (hα.trans (congrArg TwoClass.bordismClass hx').symm))).isReached hWr
  have himg : ψ '' range j₁ = range j₁' := by
    refine Subset.antisymm (fun _ ⟨_, ⟨p, rfl⟩, hp⟩ =>
      hp ▸ mem_range_of_isReached ψ hX hxz hxz' hwz' hu'.2.2.1.2.1 p) ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨_, mem_range_of_isReached ψ.symm hX' hxz' hxz hwz hu.2.2.1.2.1 p, ψ.apply_symm_apply _⟩
  constructor
  · obtain ⟨hψo, r, hr, hs, ht, hi, ho⟩ := hψ
    obtain ⟨G, hG, hGj⟩ := exists_diffeomorph_of_image hxz.injective hxz.isLocalDiffeomorph
      hxz.preserves hxz'.injective hxz'.isLocalDiffeomorph hxz'.preserves ψ hψo himg
    have hinj := hxz'.injective
    refine B.hom₂.injective (hx.symm.trans ((IsRelated.mk_eq_mk hdet
      ⟨G, ⟨hG, r, hr, ?_, ?_, ?_, ?_⟩,
      fun U U' hU hU' e s => hxz.signature_iff hxz' hψs G.surjective hGj hU hU' e s⟩).trans hx'))
    · obtain ⟨⟨m₁, m₂, hm, he, -⟩, -⟩ := hu
      obtain ⟨⟨m₁', m₂', hm', he', -⟩, -⟩ := hu'
      rintro ⟨u, p⟩ hp
      refine hinj ((hGj _).trans ?_)
      rw [← he, ← he', hs _ hp, (eq_of_homUnion hm hm').1 p]
    · obtain ⟨-, ⟨n₁, n₂, hn, he, -⟩, -⟩ := hu
      obtain ⟨-, ⟨n₁', n₂', hn', he', -⟩, -⟩ := hu'
      rintro ⟨u, p⟩ hp
      refine hinj ((hGj _).trans ?_)
      rw [← he, ← he', ht _ hp, (eq_of_homUnion hn hn').1 p]
    · obtain ⟨-, -, -, he, -⟩ := hu
      obtain ⟨-, -, -, he', -⟩ := hu'
      obtain ⟨-, ι, -, -, -, hι, -⟩ :=
        B.obj_tensor a B.toSymMonBicat.monoidal.tensorUnit.unit
      rintro ⟨v, u, p⟩ hp
      refine hinj ((hGj _).trans ?_)
      rw [← he v u p (ι p) (hι _ p), ← he' v u p (ι p) (hι _ p)]
      exact hi _ hp
    · obtain ⟨-, -, -, -, -, he, -⟩ := hu
      obtain ⟨-, -, -, -, -, he', -⟩ := hu'
      obtain ⟨-, ι, -, -, -, hι, -⟩ :=
        B.obj_tensor b B.toSymMonBicat.monoidal.tensorUnit.unit
      rintro ⟨v, u, p⟩ hp
      refine hinj ((hGj _).trans ?_)
      rw [← he v u p (ι p) (hι _ p), ← he' v u p (ι p) (hι _ p)]
      exact ho _ hp
  -- the closed pieces
  choose y hy using fun i => Quot.exists_rep (B.hom₂ (β i))
  choose y' hy' using fun i => Quot.exists_rep (B.hom₂ (β' i))
  obtain ⟨J, hJ, hJd, hJc⟩ := exists_isWeightSummand_prod β y hy w hw
  obtain ⟨J', hJ', hJd', hJc'⟩ := exists_isWeightSummand_prod β' y' hy' w' hw'
  have hco : ∀ i, ConnectedSpace (y i).bordism.carrier := fun i => by
    obtain ⟨V, hV, hVc⟩ := hconn i
    obtain ⟨φ, -⟩ := TwoBordism.Class.mk_eq_mk_iff.1
      (hV.trans (congrArg TwoClass.bordismClass (hy i)).symm)
    exact φ.surjective.connectedSpace φ.continuous
  have hco' : ∀ i, ConnectedSpace (y' i).bordism.carrier := fun i => by
    obtain ⟨V, hV, hVc⟩ := hconn i
    obtain ⟨φ, -⟩ := TwoBordism.Class.mk_eq_mk_iff.1
      (hV.trans ((hβ i).trans (congrArg TwoClass.bordismClass (hy' i)).symm))
    exact φ.surjective.connectedSpace φ.continuous
  have hL := fun i => (hJ i).trans hwz
  have hL' := fun i => (hJ' i).trans hwz'
  obtain ⟨σ, hσ⟩ := exists_perm_of_decompositions ψ.toHomeomorph
    (R := fun i => range (j₂ ∘ J i)) (R' := fun i => range (j₂' ∘ J' i))
    (fun i j e => by
      simp only [onFun, range_comp]
      exact disjoint_image_of_injective hwz.injective (hJd e))
    (fun i j e => by
      simp only [onFun, range_comp]
      exact disjoint_image_of_injective hwz'.injective (hJd' e))
    (fun i => ⟨isPreconnected_range (hL i).isLocalDiffeomorph.contMDiff.continuous,
      range_nonempty _⟩)
    (fun i => ⟨isPreconnected_range (hL' i).isLocalDiffeomorph.contMDiff.continuous,
      range_nonempty _⟩)
    (fun i => ⟨(isCompact_range (hL i).isLocalDiffeomorph.contMDiff.continuous).isClosed,
      (hL i).isLocalDiffeomorph.isOpenMap.isOpen_range⟩)
    (fun i => ⟨(isCompact_range (hL' i).isLocalDiffeomorph.contMDiff.continuous).isClosed,
      (hL' i).isLocalDiffeomorph.isOpenMap.isOpen_range⟩)
    (fun i => by
      rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
      rcases hu'.2.2.1.2.1.sup_eq_top.ge (mem_univ (ψ (j₂ (J i p)))) with h' | ⟨q, hq⟩
      · obtain ⟨_, ⟨c, rfl⟩, hc⟩ := himg.ge h'
        exact (disjoint_left.1 hu.2.2.1.2.1.disjoint ⟨c, ψ.injective hc⟩ ⟨J i p, rfl⟩).elim
      · obtain ⟨j, c, rfl⟩ := hJc' q
        exact mem_iUnion.2 ⟨j, c, hq⟩)
    (fun j => by
      rintro p ⟨c, hc⟩
      rcases hu.2.2.1.2.1.sup_eq_top.ge (mem_univ p) with h' | ⟨q, rfl⟩
      · exact (disjoint_left.1 hu'.2.2.1.2.1.disjoint (himg.le (mem_image_of_mem ψ h'))
          ⟨J' j c, hc⟩).elim
      · obtain ⟨i, d, rfl⟩ := hJc q
        exact mem_iUnion.2 ⟨i, d, rfl⟩)
  have key : ∀ i, (B.hom₂ (β i)).bordismClass = (B.hom₂ (β' (σ i))).bordismClass ∧
      β i = β' (σ i) := fun i => by
    obtain ⟨G, hG, hGj⟩ := exists_diffeomorph_of_image (hL i).injective (hL i).isLocalDiffeomorph
      (hL i).preserves (hL' (σ i)).injective (hL' (σ i)).isLocalDiffeomorph (hL' (σ i)).preserves
      ψ hψ.1 (hσ i)
    obtain ⟨he, hr⟩ := equiv_and_isRelated_of_unit G hG fun U U' hU hU' e s =>
      (hL i).signature_iff (hL' (σ i)) hψs G.surjective hGj hU hU' e s
    refine ⟨?_, B.hom₂.injective
      ((hy i).symm.trans ((IsRelated.mk_eq_mk hdet₁ hr).trans (hy' (σ i))))⟩
    rw [← hy, ← hy']
    exact TwoBordism.Class.mk_eq_mk_iff.2 he
  refine ⟨σ.symm, fun i => ?_⟩
  have hi := key (σ.symm i)
  rw [σ.apply_symm_apply] at hi
  exact ⟨hi.1.trans (hβ i).symm, hi.2.symm⟩

/-- Weights give the split condition of exact shifts in a model. -/
theorem isClosedSplit_of_weightsDetermine {P : SymmetricMonoidalPresentation.{0}}
    {ψ : P.Model B.toSymMonBicat} (hdet : ∀ A A' : Obj, WeightsDetermine A A')
    {x y : FreeMonoidalCategory P.gen₀} {s t : BinarySentence P.gen₁ x y}
    {q₀ : Paragraph P.gen₂ s t} {k : ℕ}
    {r : Fin k → Paragraph P.gen₂ (unitSentence P) (unitSentence P)}
    {Over : CellRel ψ}
    (hover : ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄
      {u v : ψ.sentence f ⟶ ψ.sentence g},
      Over u v → (B.hom₂ u).bordismClass = (B.hom₂ v).bordismClass)
    (h₀ : ∃ X, TwoBordism.Class.mk X = (B.hom₂ (ψ.paragraph q₀)).bordismClass ∧ IsReached X)
    (hr : ∀ i, ∃ X : TwoBordism _ _, TwoBordism.Class.mk X =
      (B.hom₂ (ψ.paragraph (r i))).bordismClass ∧ ConnectedSpace X.carrier)
    (heq : ∀ i j, (B.hom₂ (ψ.paragraph (r i))).bordismClass =
      (B.hom₂ (ψ.paragraph (r j))).bordismClass → r i = r j) :
    IsClosedSplit Over q₀ r := by
  intro α α' β β' hα hα' hβ hβ' h
  obtain ⟨e, σ, hσ⟩ := eq_and_exists_perm_of_tensor_eq (hdet _ _) (hdet _ _) (β := β) (β' := β')
    ((hover hα).trans (hover hα').symm) (fun i => (hover (hβ i)).trans (hover (hβ' i)).symm)
    (hover hα ▸ h₀) (fun i => hover (hβ i) ▸ hr i) h
  exact ⟨e, σ, fun i => ⟨heq _ _
    ((hover (hβ (σ i))).symm.trans ((hσ i).1.trans (hover (hβ i)))), (hσ i).2⟩⟩

end BordismPresentation.Signature

end
