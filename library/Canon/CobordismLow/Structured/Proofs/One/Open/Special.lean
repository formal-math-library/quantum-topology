import Canon.CobordismLow.DimensionOne.Proofs.Lists.Renaming
import Canon.CobordismLow.DimensionOne.Proofs.Open.Equivalence
import Canon.Lemmas.HigherCat.GammaNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Product

/-!
# The bordisms without compact pieces are special

When maps of Segal's category split the labels into groups, the groupoid of labelled families of
lists is equivalent to the product of the groupoids of families over the groups.  Through the
weak equivalence with these lists, so is the space of open bordisms to the product of the spaces
over the groups; with no label it is weakly contractible.

## Main results

* `CobordismLow.DimensionOne.Lists.isEquivalence_pi'_pullFunctor`: the equivalence of groupoids.
* `CobordismLow.DimensionOne.isWeakEquivalence_pi_lift_openBord_map`: the open bordisms are
  special.
* `CobordismLow.DimensionOne.isWeakEquivalence_toUnit_openBord_zero`: no label gives a weakly
  contractible space.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CartesianMonoidalCategory (toUnit)

namespace CobordismLow.DimensionOne

namespace Lists

variable {k N : ℕ} {ι : Type} {M : ι → ℕ} {φ : ∀ i, Fin N → Option (Fin (M i))}
  {e : (Σ i, Fin (M i)) ≃ Fin N} (hφ : ∀ i β γ, φ i β = some γ ↔ β = e ⟨i, γ⟩)

include hφ

/-- The components of a group's family are those of the family with the corresponding label. -/
theorem mem_lists_pull_group (F : Family N k) (i : ι) (γ : Fin (M i)) {c : List (Pt k)} :
    c ∈ (F.pull (φ i) OrderHom.id).lists γ ↔ c ∈ F.lists (e ⟨i, γ⟩) := by
  rw [Family.mem_lists_pull]
  constructor
  · rintro ⟨β, hβ, l, hl, hc⟩
    rw [pieces_id (F.isList _ _ hl), List.mem_singleton] at hc
    rw [(hφ i β γ).1 hβ] at hl
    exact hc ▸ hl
  · exact fun hc ↦ ⟨_, (hφ i _ γ).2 rfl, c, hc,
      by rw [pieces_id (F.isList _ _ hc)]; exact List.mem_singleton_self _⟩

/-- The components with a label are those of the family of its group. -/
theorem mem_lists_group (F : Family N k) (β : Fin N) {c : List (Pt k)} :
    c ∈ F.lists β ↔
      c ∈ (F.pull (φ (e.symm β).1) OrderHom.id).lists (e.symm β).2 := by
  rw [mem_lists_pull_group hφ, Sigma.eta, Equiv.apply_symm_apply]

omit hφ in
/-- A morphism seen by the same levels acts as itself. -/
theorem toFun_pullFunctor_map_id {m' : ℕ} {ψ : Fin N → Option (Fin m')} {F G : Family N k}
    (f : F ⟶ G) {q : Pt k} (hq : q ∈ (F.pull ψ OrderHom.id).points) :
    Family.Hom.toFun ((pullFunctor ψ OrderHom.id).map f) q = Family.Hom.toFun f q :=
  (toFun_pullFunctor_map f hq).trans (Prod.ext (Family.Hom.mark_eq f q).symm rfl)

/-- Splitting the labels into groups gives an equivalence of groupoids of families. -/
theorem isEquivalence_pi'_pullFunctor :
    (Functor.pi' fun i ↦ pullFunctor (k := k) (φ i) OrderHom.id).IsEquivalence := by
  classical
  set P := Functor.pi' fun i ↦ pullFunctor (k := k) (φ i) OrderHom.id
  have : P.Faithful := ⟨fun {F G} {f g} h ↦ Family.hom_ext fun p hp ↦ by
    obtain ⟨β, l, hl, hpl⟩ := hp
    obtain ⟨⟨i, γ⟩, rfl⟩ := e.surjective β
    have hp' := Family.mem_points ((mem_lists_pull_group hφ F i γ).2 hl) hpl
    have h' := congrArg (fun t ↦ Family.Hom.toFun (t i) p) h
    exact (toFun_pullFunctor_map_id f hp').symm.trans (h'.trans (toFun_pullFunctor_map_id g hp'))⟩
  have : P.Full := ⟨fun {F G} h ↦ by
    let q : ∀ β, {l // l ∈ F.lists β} ≃ {l // l ∈ G.lists β} := fun β ↦
      (Equiv.subtypeEquivRight fun _ ↦ mem_lists_group hφ F β).trans
        ((Family.Hom.listEquiv (h (e.symm β).1) (e.symm β).2).trans
          (Equiv.subtypeEquivRight fun _ ↦ (mem_lists_group hφ G β).symm))
    obtain ⟨f, hf⟩ := Family.exists_hom q fun β l ↦
      Family.Hom.shape_map (h (e.symm β).1) l.1
    refine ⟨f, funext fun i ↦ Family.hom_ext fun p hp ↦ ?_⟩
    refine (toFun_pullFunctor_map_id f hp).trans ?_
    obtain ⟨γ, l, hl, hpl⟩ := hp
    have hlF := (mem_lists_pull_group hφ F i γ).1 hl
    have hl' : l.map (Family.Hom.toFun f) = l.map (h (e.symm (e ⟨i, γ⟩)).1).toFun :=
      hf (e ⟨i, γ⟩) ⟨l, hlF⟩
    have hx : (h (e.symm (e ⟨i, γ⟩)).1).toFun = (h i).toFun :=
      congrArg (fun x : Σ i, Fin (M i) ↦ (h x.1).toFun) (e.symm_apply_apply ⟨i, γ⟩)
    exact List.map_inj_left.1 (hl'.trans (congrArg (fun t ↦ l.map t) hx)) p hpl⟩
  have : P.EssSurj := ⟨fun G ↦ by
    let S : (Σ i, Fin (M i)) → List (List (Crossing k Unit)) :=
      fun x ↦ ((G x.1).lists x.2).toList.map shape
    have hL : ∀ β, ∀ l ∈ S (e.symm β), IsList l := fun β l hl ↦ by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl
      exact isList_shape_iff.2 ((G (e.symm β).1).isList _ _ (Finset.mem_toList.1 hc))
    let F := Family.ofShapes (fun β ↦ S (e.symm β)) hL
    refine ⟨F, ⟨Pi.isoMk fun i ↦ ?_⟩⟩
    have hq : ∀ γ, ∃ q : {l // l ∈ (F.pull (φ i) OrderHom.id).lists γ} ≃
        {l // l ∈ (G i).lists γ}, ∀ l, shape (q l).1 = shape l.1 := fun γ ↦ by
      obtain ⟨a, ha⟩ := Family.exists_equiv_ofShapes (fun β ↦ S (e.symm β)) hL (e ⟨i, γ⟩)
      have hS : S (e.symm (e ⟨i, γ⟩)) = S ⟨i, γ⟩ := congrArg S (e.symm_apply_apply _)
      let L := ((G i).lists γ).toList
      have hlen : (S (e.symm (e ⟨i, γ⟩))).length = L.length := by
        rw [hS]
        exact List.length_map _
      let b : {l // l ∈ F.lists (e ⟨i, γ⟩)} ≃ {l // l ∈ (G i).lists γ} :=
        (a.symm.trans (finCongr hlen)).trans
          ((List.Nodup.getEquiv L (Finset.nodup_toList _)).trans
            (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_toList))
      refine ⟨(Equiv.subtypeEquivRight fun _ ↦ mem_lists_pull_group hφ F i γ).trans b,
        fun l ↦ ?_⟩
      obtain ⟨n, hn⟩ := a.surjective ⟨l.1, (mem_lists_pull_group hφ F i γ).1 l.2⟩
      have hl : shape l.1 = (S (e.symm (e ⟨i, γ⟩)))[n] :=
        (congrArg (fun t : {l // l ∈ F.lists (e ⟨i, γ⟩)} ↦ shape t.1) hn).symm.trans (ha n)
      rw [hl]
      show shape (b ⟨l.1, _⟩).1 = _
      rw [← hn]
      simp only [b, Equiv.trans_apply, Equiv.symm_apply_apply]
      show shape (L[(finCongr hlen n : ℕ)]'(finCongr hlen n).2) = _
      simp only [finCongr_apply_coe, Fin.getElem_fin]
      simp [S, L]
    choose q hq using hq
    exact asIso (Family.homEquiv.symm ⟨q, hq⟩)⟩
  exact { }

end Lists

/-- The labels kept by a map that picks a group. -/
theorem labelMap_eq_some_iff {ι : Type} (M : ι → ℕ) {N : ℕ}
    (φ : ∀ i, @Quiver.Hom SegalGamma _ N (M i)) (e : (Σ i, Fin (M i)) ≃ Fin N)
    (hφ : ∀ i γ, φ i ≫ SegalGamma.segalMorphism (M i) γ =
      SegalGamma.segalMorphism N (e ⟨i, γ⟩)) (i : ι) (β : Fin N) (γ : Fin (M i)) :
    Lists.labelMap (φ i) β = some γ ↔ β = e ⟨i, γ⟩ := by
  have h : (if ((φ i).hom.toFun β.succ).val = γ.succ.val then (1 : Fin 2) else 0) =
      if β.succ.val = (e ⟨i, γ⟩).succ.val then (1 : Fin 2) else 0 :=
    congrArg (fun t : @Quiver.Hom SegalGamma _ N (1 : ℕ) ↦ t.hom.toFun β.succ) (hφ i γ)
  have h' : ((φ i).hom.toFun β.succ).val = γ.succ.val ↔ β.succ.val = (e ⟨i, γ⟩).succ.val := by
    by_cases h₁ : ((φ i).hom.toFun β.succ).val = γ.succ.val <;>
      by_cases h₂ : β.succ.val = (e ⟨i, γ⟩).succ.val <;> simp_all
  simp only [Fin.val_inj, Fin.succ_inj] at h'
  refine Iff.trans ?_ h'
  show finSuccEquiv (M i) ((φ i).hom.toFun β.succ) = some γ ↔ _
  rw [← finSuccEquiv_succ, Equiv.apply_eq_iff_eq]

/-- **The open bordisms are special.** Maps of labels that split them into finitely many groups
give a weak equivalence onto the product over the groups. -/
theorem isWeakEquivalence_pi_lift_openBord_map {ι : Type} [Finite ι] (M : ι → ℕ) {N : ℕ}
    (φ : ∀ i, @Quiver.Hom SegalGamma _ N (M i)) (e : (Σ i, Fin (M i)) ≃ Fin N)
    (hφ : ∀ i γ, φ i ≫ SegalGamma.segalMorphism (M i) γ =
      SegalGamma.segalMorphism N (e ⟨i, γ⟩)) (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence
      (Pi.lift fun i ↦ openBord.map ((φ i, 𝟙 K) : ((N, K) : Index) ⟶ (M i, K))) := by
  let u : ∀ i, ((N, K) : Index) ⟶ (M i, K) := fun i ↦ (φ i, 𝟙 K)
  have hG : HigherCat.IsWeakEquivalence (Pi.lift fun i ↦ Lists.listsDiagram.map (u i)) :=
    isWeakEquivalence_pi_lift_nerveMap
      (fun i ↦ Lists.pullFunctor (k := (K.unop 0).len) (Lists.labelMap (φ i)) OrderHom.id)
      (Lists.isEquivalence_pi'_pullFunctor fun i β γ ↦ labelMap_eq_some_iff M φ e hφ i β γ)
  have hT : ∀ d, Canon.IsWeakEquivalence (toListBord.app d) := fun d ↦
    (HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_toListBord_app d)
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).1
    ((Canon.IsWeakEquivalence.comp_iff_left
      (Canon.isWeakEquivalence_piMap (fun i ↦ toListBord.app ((M i, K) : Index)) fun i ↦
          hT _)).1 ?_)
  have e' : (Pi.lift fun i ↦ openBord.map (u i)) ≫
      Limits.Pi.map (fun i ↦ toListBord.app ((M i, K) : Index)) =
      toListBord.app ((N, K) : Index) ≫ Pi.lift fun i ↦ Lists.listsDiagram.map (u i) :=
    Pi.hom_ext _ _ fun i ↦ by
      rw [Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc, Category.assoc, Pi.lift_π,
        NatTrans.naturality]
  exact (congrArg Canon.IsWeakEquivalence e').mpr
    ((hT _).comp ((HigherCat.Bridge.isWeakEquivalence_iff _).2 hG))

/-- With no label the open bordisms form a weakly contractible space. -/
theorem isWeakEquivalence_toUnit_openBord_zero (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence (toUnit (openBord.obj (((0 : ℕ) : SegalGamma), K))) := by
  let M : Fin 0 → ℕ := fun i ↦ i.elim0
  let F := fun i : Fin 0 ↦ openBord.obj (((M i : ℕ) : SegalGamma), K)
  have h := (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_pi_lift_openBord_map M (N := 0) (fun i ↦ i.elim0) (Equiv.equivOfIsEmpty _ _)
      (fun i ↦ i.elim0) K)
  have : IsIso (toUnit (∏ᶜ F)) := ⟨⟨Pi.lift fun i ↦ i.elim0,
    Pi.hom_ext _ _ fun i ↦ i.elim0, CartesianMonoidalCategory.toUnit_unique _ _⟩⟩
  have h' := h.comp (Canon.IsWeakEquivalence.of_isIso (toUnit (∏ᶜ F)))
  exact (congrArg Canon.IsWeakEquivalence (CartesianMonoidalCategory.toUnit_unique _ _)).mp h'

end CobordismLow.DimensionOne
