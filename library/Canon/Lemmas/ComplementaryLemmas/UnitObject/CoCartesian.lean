import Canon.AlgebraicTopology.Quasicategory.Operad.MonoidalStructure
import Canon.Lemmas.ComplementaryLemmas.UnitObject.Collapse
import Canon.Lemmas.ComplementaryLemmas.UnitObject.WeakColimit
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.Quasicategory.SliceUnderApex

/-!
# CoCartesian edges are operadic colimits

Let `p : C ⟶ O` be a coCartesian fibration of infinity-operads.  The sum with an object of `C`
preserves `p`-coCartesian edges: the sum of an edge is followed by inert edges to the given edge and
to an identity, and inert edges over the two collapse maps detect invertible edges.  So a
coCartesian edge is an operadic colimit of its source.  In particular there are unit objects if `O`
is unital.

## Main results

* `ComplementaryLemmas.UnitObject.isCocartesianEdge_concat`: sums preserve coCartesian edges.
* `ComplementaryLemmas.UnitObject.exists_isOperadicColimitDiagram_of_isCocartesianEdge`: a coCartesian edge
  from an object over `⟨0⟩` is an operadic colimit diagram.
* `ComplementaryLemmas.UnitObject.exists_isCocartesianEdge_of_isUnitalOperad`: existence of such edges.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat FurtherTheory.InertLifts FoundationalLemmas.InfinityOperad

noncomputable section

namespace ComplementaryLemmas.UnitObject

variable {K C : SSet.{u}}

/-- The component of a transformation at a vertex. -/
theorem natTransComponent_eq (H : K ⊗ Δ[1] ⟶ C) (v : K _⦋0⦌) : natTransComponent H v =
    H.app _ ((K.σ 0 v, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) : (K ⊗ Δ[1] : SSet.{u}) _⦋1⦌) :=
  congrArg (H.app _) (Prod.ext (congrArg (fun α => K.map α v)
    (congrArg Quiver.Hom.op (Subsingleton.elim _ _))) rfl)

/-- A transformation gives a commutative square at every edge. -/
theorem exists_square (H : K ⊗ Δ[1] ⟶ C) (f : K _⦋1⦌) : ∃ A B : C _⦋2⦌,
    C.δ 2 A = (ι₀ ≫ H).app _ f ∧ C.δ 0 A = natTransComponent H (K.δ 0 f) ∧
    C.δ 2 B = natTransComponent H (K.δ 1 f) ∧ C.δ 0 B = (ι₁ ≫ H).app _ f ∧ C.δ 1 A = C.δ 1 B := by
  let ε : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  refine ⟨H.app _ ((K.σ 1 f, (Δ[1] : SSet.{u}).σ 0 ε) : (K ⊗ Δ[1] : SSet.{u}) _⦋2⦌),
    H.app _ ((K.σ 0 f, (Δ[1] : SSet.{u}).σ 1 ε) : (K ⊗ Δ[1] : SSet.{u}) _⦋2⦌), ?_, ?_, ?_, ?_, ?_⟩
  · refine (SSet.δ_naturality_apply H 2 _).symm.trans (congrArg (H.app _) (Prod.ext
      (SSet.δ_comp_σ_succ_apply (S := K) 1 f) (SSet.stdSimplex.ext _ _ fun i => ?_)))
    fin_cases i <;> rfl
  · exact (SSet.δ_naturality_apply H 0 _).symm.trans ((congrArg (H.app _) (Prod.ext
      (SSet.δ_comp_σ_of_le_apply (S := K) (i := 0) (j := 0) le_rfl f)
      (SSet.δ_comp_σ_self_apply (S := Δ[1]) 0 ε))).trans (natTransComponent_eq H _).symm)
  · exact (SSet.δ_naturality_apply H 2 _).symm.trans ((congrArg (H.app _) (Prod.ext
      (SSet.δ_comp_σ_of_gt_apply (S := K) (i := 1) (j := 0) (by decide) f)
      (SSet.δ_comp_σ_succ_apply (S := Δ[1]) 1 ε))).trans (natTransComponent_eq H _).symm)
  · refine (SSet.δ_naturality_apply H 0 _).symm.trans (congrArg (H.app _) (Prod.ext
      (SSet.δ_comp_σ_self_apply (S := K) 0 f) (SSet.stdSimplex.ext _ _ fun i => ?_)))
    fin_cases i <;> rfl
  · exact (SSet.δ_naturality_apply H 1 _).symm.trans ((congrArg (H.app _) (Prod.ext
      ((SSet.δ_comp_σ_self_apply (S := K) 1 f).trans (SSet.δ_comp_σ_succ_apply (S := K) 0 f).symm)
      ((SSet.δ_comp_σ_succ_apply (S := Δ[1]) 0 ε).trans
        (SSet.δ_comp_σ_self_apply (S := Δ[1]) 1 ε).symm))).trans (SSet.δ_naturality_apply H 1 _))

section Main

variable {C O : SSet.{u}} {pO : O ⟶ finPointedNerve.{u}} {p : C ⟶ O}

/-- **The sum with an object preserves coCartesian edges.** -/
theorem isCocartesianEdge_concat (hp : IsOMonoidal pO p) {c : C _⦋0⦌}
    {T : (activeSubcategory (p ≫ pO) : SSet.{u}) ⟶ activeSubcategory (p ≫ pO)}
    (hT : IsConcatWith (p ≫ pO) c T) (f : (activeSubcategory (p ≫ pO) : SSet.{u}) _⦋1⦌)
    (hf : IsCocartesianEdge p ((activeSubcategory (p ≫ pO)).ι.app _ f)) :
    IsCocartesianEdge p ((activeSubcategory (p ≫ pO)).ι.app _ (T.app _ f)) := by
  obtain ⟨πl, πr, hl₀, hr₀, hl₁, hr₁, hπ⟩ := hT
  have hC := SSet.quasicategory_of_innerFibrations_finPointedNerve _ hp.totalOperad.1
  have hO := SSet.quasicategory_of_innerFibrations_finPointedNerve _ hp.operad.1
  have hi : InnerFibration p := ⟨hp.cocartesian.1⟩
  have hin : ∀ e, IsInertOver (p ≫ pO) e → IsCoCartesianEdge p e := fun e he =>
    ((isCocartesianEdge_iff _ _).1 he.2).of_comp hi
      ((isCocartesianEdge_iff _ _).1 (hp.inert e he).2)
  obtain ⟨A, B, hA₂, hA₀, hB₂, hB₀, hAB⟩ := exists_square πl f
  obtain ⟨A', B', hA'₂, hA'₀, hB'₂, hB'₀, hAB'⟩ := exists_square πr f
  obtain ⟨-, -, -, -, hul, hur, -, -⟩ := hπ ((activeSubcategory (p ≫ pO) : SSet.{u}).δ 1 f)
  obtain ⟨m, k, -, -, hvl, hvr, hql, hqr⟩ := hπ ((activeSubcategory (p ≫ pO) : SSet.{u}).δ 0 f)
  rw [hl₀] at hA₂
  rw [hr₀] at hA'₂
  rw [hl₁] at hB₀
  rw [hr₁] at hB'₀
  let t := (activeSubcategory (p ≫ pO)).ι.app _ (T.app _ f)
  have hD : IsCoCartesianEdge p (C.δ 1 A) := by
    rw [hAB]
    exact IsCoCartesianEdge.long_of_triangle hi B (hB₂ ▸ hin _ hul)
      (hB₀ ▸ (isCocartesianEdge_iff _ _).1 hf)
  have hD' : IsCoCartesianEdge p (C.δ 1 A') := by
    rw [hAB']
    refine IsCoCartesianEdge.long_of_triangle hi B' (hB'₂ ▸ hin _ hur) (hB'₀ ▸ ?_)
    rw [show (const c : (activeSubcategory (p ≫ pO) : SSet.{u}) ⟶ C).app _ f =
      (SSet.Edge.id c).edge from congrArg (fun α => C.map α c)
        (congrArg Quiver.Hom.op (Subsingleton.elim _ _))]
    exact isCoCartesianEdge_of_isInvertibleEdge hi _ ⟨(SSet.Edge.InvStruct.invStructId _).ofEq rfl⟩
  obtain ⟨g, hg₁, hpg, hg⟩ := hp.cocartesian.2 (C.δ 1 t) (p.app _ t)
    (SSet.δ_naturality_apply p 1 t).symm
  obtain ⟨H, hH₂, hH₁, hpH⟩ := ((isCocartesianEdge_iff _ _).1 hg).exists_two_simplex t hg₁.symm
    (O.σ 1 (p.app _ t)) ((SSet.δ_comp_σ_succ_apply (S := O) 1 _).trans hpg.symm)
    (SSet.δ_comp_σ_self_apply (S := O) 1 _)
  let h := C.δ 0 H
  have hh₀ : C.δ 0 h = C.δ 0 t := (δ_comp_δ_self_apply (S := C) (i := (0 : Fin 2)) H).trans
    (congrArg (C.δ 0) hH₁)
  have hh₁ : C.δ 1 h = C.δ 0 g := (δ_comp_δ_apply (S := C) (i := (0 : Fin 2)) (j := (1 : Fin 2))
    (Fin.zero_le _) H).symm.trans (congrArg (C.δ 0) hH₂)
  have hph : p.app _ h = O.σ 0 (p.app _ (C.δ 0 h)) :=
    (SSet.δ_naturality_apply p 0 H).trans ((congrArg (O.δ 0) hpH).trans
      ((SSet.δ_comp_σ_of_le_apply (S := O) (i := 0) (j := 0) le_rfl _).trans (congrArg (O.σ 0)
        ((SSet.δ_naturality_apply p 0 t).symm.trans (congrArg _ hh₀.symm)))))
  let g' : SSet.Edge (C.δ 1 t) (C.δ 0 g) := SSet.Edge.mk g hg₁ rfl
  let h' : SSet.Edge (C.δ 0 g) (C.δ 0 t) := SSet.Edge.mk h hh₁ hh₀
  let t' : SSet.Edge (C.δ 1 t) (C.δ 0 t) := SSet.Edge.mk t rfl rfl
  have hgh : edgeClass g' ≫ edgeClass h' = edgeClass t' :=
    (TwoCells.nonempty_compStruct_iff g' h' t').1 ⟨SSet.Edge.CompStruct.mk H hH₂ rfl hH₁⟩
  -- the composites with the two inert edges
  have key : ∀ A : C _⦋2⦌, C.δ 2 A = t → IsCoCartesianEdge p (C.δ 1 A) →
      IsInertOver (p ≫ pO) (C.δ 0 A) → ∃ (y : C _⦋0⦌) (a : SSet.Edge (C.δ 0 t) y)
        (a' : SSet.Edge (C.δ 0 g) y), a.edge = C.δ 0 A ∧ IsCoCartesianEdge (p ≫ pO) a'.edge ∧
          edgeClass h' ≫ edgeClass a = edgeClass a' := by
    intro A hA₂ hA₁ hA₀
    have hs : C.δ 1 (C.δ 0 A) = C.δ 0 t :=
      (δ_comp_δ_apply (S := C) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) A).symm.trans
        (congrArg (C.δ 0) hA₂)
    have : InnerFibration p := hi
    obtain ⟨V, hV₂, hV₀, hpV⟩ := exists_triangle_over (p := p) (hs.trans hh₀.symm) hph
    let a : SSet.Edge (C.δ 0 t) (C.δ 0 (C.δ 0 A)) := SSet.Edge.mk (C.δ 0 A) hs rfl
    let a' : SSet.Edge (C.δ 0 g) (C.δ 0 (C.δ 0 A)) := SSet.Edge.mk (C.δ 1 V)
      ((δ_comp_δ_self_apply (S := C) (i := (1 : Fin 2)) V).trans
        ((congrArg (C.δ 1) hV₂).trans hh₁))
      ((δ_comp_δ_self_apply (S := C) (i := (0 : Fin 2)) V).symm.trans (congrArg (C.δ 0) hV₀))
    let d : SSet.Edge (C.δ 1 t) (C.δ 0 (C.δ 0 A)) := SSet.Edge.mk (C.δ 1 A)
      ((δ_comp_δ_self_apply (S := C) (i := (1 : Fin 2)) A).trans (congrArg (C.δ 1) hA₂))
      (δ_comp_δ_self_apply (S := C) (i := (0 : Fin 2)) A).symm
    have h₁ : edgeClass h' ≫ edgeClass a = edgeClass a' :=
      (TwoCells.nonempty_compStruct_iff h' a a').1 ⟨SSet.Edge.CompStruct.mk V hV₂ hV₀ rfl⟩
    have h₂ : edgeClass t' ≫ edgeClass a = edgeClass d :=
      (TwoCells.nonempty_compStruct_iff t' a d).1 ⟨SSet.Edge.CompStruct.mk A hA₂ rfl rfl⟩
    have hpa : p.app _ a'.edge = p.app _ (C.δ 0 A) :=
      (SSet.δ_naturality_apply p 1 V).trans ((congrArg (O.δ 1) hpV).trans
        (SSet.δ_comp_σ_succ_apply (S := O) 0 _))
    refine ⟨_, a, a', rfl, IsCoCartesianEdge.comp_of_app (isCoCartesianEdge_of_comp hi
      (f := g') (k := d) (by rw [← h₁, ← Category.assoc, hgh, h₂])
      ((isCocartesianEdge_iff _ _).1 hg) hA₁) ?_, h₁⟩
    rw [hpa]
    exact (isCocartesianEdge_iff _ _).1 (hp.inert _ hA₀).2
  obtain ⟨y, a, a', ha, ha', h₁⟩ := key A hA₂ hD (hA₀ ▸ hvl)
  obtain ⟨z, b, b', hb, hb', h₂⟩ := key A' hA'₂ hD' (hA'₀ ▸ hvr)
  have hqh : (p ≫ pO).app _ h = finPointedNerve.σ 0 ((p ≫ pO).app _ (C.δ 0 t)) :=
    (congrArg (pO.app _) hph).trans ((SSet.σ_naturality_apply pO 0 _).trans
      (congrArg (fun v => finPointedNerve.σ 0 ((p ≫ pO).app _ v)) hh₀))
  have hinv : C.IsInvertibleEdge h'.edge := isInvertibleEdge_of_collapse hp.totalOperad hqh
    ((congrArg _ (ha.trans hA₀)).trans hql) ((congrArg _ (hb.trans hA'₀)).trans hqr)
    ((isCocartesianEdge_iff _ _).1 (by rw [ha, hA₀]; exact hvl.2)) ha'
    ((isCocartesianEdge_iff _ _).1 (by rw [hb, hA'₀]; exact hvr.2)) hb' h₁ h₂
  exact (isCocartesianEdge_iff _ _).2 (isCoCartesianEdge_comp hi hgh
    ((isCocartesianEdge_iff _ _).1 hg) (isCoCartesianEdge_of_isInvertibleEdge hi h' hinv))

/-- **CoCartesian edges are operadic colimits of their sources.** -/
theorem isOperadicColimitDiagram_of_isCocartesianEdge (hp : IsOMonoidal pO p)
    (k : rightCone (Δ[0] : SSet.{u}) ⟶ (activeSubcategory (p ≫ pO) : SSet.{u}))
    (hk : IsCocartesianEdge p ((activeSubcategory (p ≫ pO)).ι.app _ (k.app _ coneEdge))) :
    IsOperadicColimitDiagram pO p k := fun _ T hT =>
  isWeakOperadicColimit_of_isCocartesianEdge pO p (k ≫ T)
    (isCocartesianEdge_concat hp hT (k.app _ coneEdge) hk)

/-- All maps of an active arrow are active. -/
theorem isActive_map {F : ComposableArrows FinPointed 1} (hF : FinPointed.IsActive F.hom)
    {i j : Fin 2} (h : i ⟶ j) : FinPointed.IsActive (F.map h) := by
  have hid : ∀ (i : Fin 2) (h : i ⟶ i), FinPointed.IsActive (F.map h) := fun i h x hx => by
    rw [Subsingleton.elim h (𝟙 i), F.map_id] at hx
    exact hx
  fin_cases i <;> fin_cases j
  · exact hid _ h
  · exact hF
  · exact absurd (leOfHom h) (by decide)
  · exact hid _ h

/-- An active edge is a map on the right cone of a point. -/
theorem exists_app_coneEdge_eq {r : C ⟶ finPointedNerve.{u}} (f : C _⦋1⦌) (hf : IsActiveOver r f) :
    ∃ k : rightCone (Δ[0] : SSet.{u}) ⟶ (activeSubcategory r : SSet.{u}),
      (activeSubcategory r).ι.app _ (k.app _ coneEdge) = f := by
  obtain ⟨F, hF⟩ := ComplementaryLemmas.PointJoin.exists_app_cone_eq (k := 0) f
  obtain ⟨k, hk⟩ := exists_lift_activeSubcategory (r := r) F fun e => by
    let e₀ := (inv (ComplementaryLemmas.PointJoin.coneSimplex 0)).app _ e
    have he : F.app _ e = C.map (SSet.stdSimplex.objEquiv e₀).op f := by
      have h₁ : ComplementaryLemmas.PointJoin.coneSimplex 0 ≫ F = SSet.yonedaEquiv.symm f :=
        (yonedaEquiv_symm_comp _ _).trans (congrArg _ hF)
      have h₂ : F = inv (ComplementaryLemmas.PointJoin.coneSimplex 0) ≫ SSet.yonedaEquiv.symm f := by
        rw [← h₁, IsIso.inv_hom_id_assoc]
      rw [h₂]
      rfl
    change FinPointed.IsActive (r.app _ (F.app _ e)).down.hom
    rw [he, NatTrans.naturality_apply]
    exact isActive_map hf (homOfLE ((SSet.stdSimplex.objEquiv e₀).toOrderHom.monotone
      (Fin.zero_le (1 : Fin 2))))
  exact ⟨k, (congrArg (fun t => t.app _ coneEdge) hk).trans hF⟩

/-- **CoCartesian edges from objects over `⟨0⟩` are operadic colimits.** -/
theorem exists_isOperadicColimitDiagram_of_isCocartesianEdge (hp : IsOMonoidal pO p) {f : C _⦋1⦌}
    (hf : IsCocartesianEdge p f) (h₀ : (p ≫ pO).app _ (C.δ 1 f) = finStarVertex 0) :
    ∃ k : rightCone (Δ[0] : SSet.{u}) ⟶ (activeSubcategory (p ≫ pO) : SSet.{u}),
      (activeSubcategory (p ≫ pO)).ι.app _ (k.app _ coneEdge) = f ∧
        IsOperadicColimitDiagram pO p k := by
  obtain ⟨k, hk⟩ := exists_app_coneEdge_eq (r := p ≫ pO) f fun i _ => by
    have h₁ : ((p ≫ pO).app _ f).down.obj 0 = (0 : ℕ) :=
      congrArg (fun z => z.down.obj 0) ((SSet.δ_naturality_apply (p ≫ pO) 1 f).symm.trans h₀)
    cases i with
    | none => rfl
    | some i => exact (Nat.not_lt_zero _ (lt_of_lt_of_eq i.isLt h₁)).elim
  exact ⟨k, hk, isOperadicColimitDiagram_of_isCocartesianEdge hp k (hk.symm ▸ hf)⟩

/-- **A coCartesian fibration over a unital infinity-operad has coCartesian edges from objects over
`⟨0⟩` to objects over every object of the base.** -/
theorem exists_isCocartesianEdge_of_isUnitalOperad (hp : IsOMonoidal pO p)
    (hO : IsUnitalOperad pO) (X : O _⦋0⦌) : ∃ f : C _⦋1⦌,
      (p ≫ pO).app _ (C.δ 1 f) = finStarVertex 0 ∧ p.app _ (C.δ 0 f) = X ∧
        IsCocartesianEdge p f := by
  have hO' := SSet.quasicategory_of_innerFibrations_finPointedNerve _ hp.operad.1
  obtain ⟨c₀, -, hc₀, -⟩ := hp.totalOperad.2.2.2 0 Fin.elim0 fun i => i.elim0
  obtain ⟨v, hv, hv'⟩ := hO
  have hP : IsRelativeProduct pO v (Fin.elim0 : Fin 0 → O _⦋1⦌) :=
    hp.operad.2.2.1 0 v _ hv fun i => i.elim0
  obtain ⟨e, he₁, he₀, -, -⟩ := exists_edge_of_components hP (fun i => i.elim0)
    (y := p.app _ c₀) (finPointedNerve.σ 0 (finStarVertex 0))
    ((SSet.δ_comp_σ_succ_apply (S := finPointedNerve) 0 _).trans hc₀.symm)
    ((SSet.δ_comp_σ_self_apply (S := finPointedNerve) 0 _).trans hv.symm)
    Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) Fin.elim0 (fun i => i.elim0)
    (fun i => i.elim0) fun i => i.elim0
  obtain ⟨e'⟩ := hv'.nonempty_edge X
  obtain ⟨d, -⟩ := TwoCells.exists_homMk_eq (edgeClass (SSet.Edge.mk e he₁ he₀) ≫ edgeClass e')
  obtain ⟨f, hf₁, hpf, hf⟩ := hp.cocartesian.2 c₀ d.edge d.src_eq
  refine ⟨f, hf₁.symm ▸ hc₀, ?_, hf⟩
  rw [SSet.δ_naturality_apply, hpf, d.tgt_eq]

end Main

end ComplementaryLemmas.UnitObject
