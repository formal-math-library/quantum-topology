import Canon.CobordismProgram.BaseChange.Proofs.TotalLift
import Canon.Models.WeakEquivalence.Lifting
import Canon.Lemmas.CobordismLow.Equivariant.FibreLiftEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.KanFields

/-!
# Maps of values with cube lifts induce weak equivalences of bordisms with fields

Let a map of values keep and reflect admissibility and have cube lifts.  A family of bordisms with
fields over a simplex whose boundary is lifted lifts: the values lift over the total space.  So
the map of bordisms with fields is a trivial fibration at every index.

## Main results

* `CobordismProgram.BaseChange.isWeakEquivalence_fieldBordMap_of_hasCubeLifts`: the theorem.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat

noncomputable section

namespace CobordismProgram.BaseChange

open CobordismLow.Opens (fieldBord fieldBordMap value)

variable {n : ℕ} {D E : FieldType n} {v : C(D.Value, E.Value)}
  {hv : ∀ W x, D.IsAdmissible W x → E.IsAdmissible W (v x)}

/-- The faces of a boundary with fields agree where they meet. -/
theorem sameFieldMember_boundary {q : ℕ} {d : CobordismLow.Local.Index n}
    (t : (∂Δ[q + 1] : SSet.{0}) ⟶ (fieldBord D).obj d) (i j : Fin (q + 2))
    (a a' : TopologicalSimplex q)
    (h : TopologicalSimplex.map (SimplexCategory.δ i) a =
      TopologicalSimplex.map (SimplexCategory.δ j) a') :
    StructuredFamily.SameFieldMember (D := D) (a := ⦋q⦌) (b := ⦋q⦌)
      (SSet.yonedaEquiv (SSet.boundary.ι i ≫ t)) a
      (SSet.yonedaEquiv (SSet.boundary.ι j ≫ t)) a' := by
  wlog hij : i ≤ j generalizing i j a a'
  · exact (this j i a' a h.symm (le_of_not_ge hij)).symm
  rcases hij.eq_or_lt with rfl | hlt
  · rw [TopologicalSimplex.map_δ_injective _ h]
    exact ⟨⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => Iff.rfl⟩, fun _ _ _ => rfl⟩
  cases q with
  | zero =>
    have := j.isLt
    have := Fin.lt_def.1 hlt
    obtain rfl : i = 0 := Fin.ext (show i.val = 0 by omega)
    obtain rfl : j = 1 := Fin.ext (show j.val = 1 by omega)
    have h₁ := (TopologicalSimplex.map (SimplexCategory.δ (0 : Fin 2)) a).2.2
    rw [Fin.sum_univ_two, TopologicalSimplex.map_δ_self, zero_add, h,
      TopologicalSimplex.map_δ_self] at h₁
    exact absurd h₁ zero_ne_one
  | succ r =>
    obtain ⟨c, rfl, rfl⟩ := TopologicalSimplex.exists_common_face hlt h
    set j' := j.pred (Fin.ne_zero_of_lt hlt)
    set i' := i.castPred (Fin.ne_last_of_lt hlt)
    have hle : i' ≤ j' := by
      simp only [i', j', Fin.le_def, Fin.coe_castPred, Fin.val_pred]
      omega
    have key : SSet.stdSimplex.δ j' ≫ SSet.boundary.ι i ≫ t =
        SSet.stdSimplex.δ i' ≫ SSet.boundary.ι j ≫ t := by
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      rw [← cancel_mono (∂Δ[r + 2] : (Δ[r + 2] : SSet.{0}).Subcomplex).ι, Category.assoc,
        Category.assoc, SSet.boundary.ι_ι, SSet.boundary.ι_ι]
      have := CosimplicialObject.δ_comp_δ (SSet.stdSimplex.{0}) hle
      simp [i', j'] at this
      exact this.symm
    have he := congrArg SSet.yonedaEquiv key
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at he
    let x : StructuredFamily (fieldStructure D) (Bridge.toCanonGamma.obj d.1).card
        (fun i => (d.2.unop i).len) ⦋r + 1⦌ := SSet.yonedaEquiv (SSet.boundary.ι i ≫ t)
    let y : StructuredFamily (fieldStructure D) (Bridge.toCanonGamma.obj d.1).card
        (fun i => (d.2.unop i).len) ⦋r + 1⦌ := SSet.yonedaEquiv (SSet.boundary.ι j ≫ t)
    have he' : x.reindex some (fun _ => OrderHom.id) (SimplexCategory.δ j') =
        y.reindex some (fun _ => OrderHom.id) (SimplexCategory.δ i') := he
    exact ((StructuredFamily.sameFieldMember_reindex x _ c).symm).trans
      (he' ▸ StructuredFamily.sameFieldMember_reindex y _ c)

section

variable {m q : ℕ} {k : Fin n → ℕ} (x : StructuredFamily (fieldStructure E) m k ⦋q + 1⦌)
  (s : Fin (q + 2) → StructuredFamily (fieldStructure D) m k ⦋q⦌)
  (hs : ∀ i, (s i).family = x.family.reindex some (fun _ => OrderHom.id) (SimplexCategory.δ i))

include hs in
/-- The faces of the lifts have the family restricted to the faces. -/
theorem mem_total_face_iff (i : Fin (q + 2)) (e : Ambient n) (a : TopologicalSimplex q) :
    (e, a) ∈ (s i).family.total ↔
      (e, TopologicalSimplex.map (SimplexCategory.δ i) a) ∈ x.family.total := by
  rw [hs i]
  exact (BordismFamily.sameMember_reindex x.family (SimplexCategory.δ i) a).mem_total_iff e

include hs in
/-- Lifts of the values of the faces of a family, agreeing where the faces meet, glue to a lift
over the boundary. -/
theorem exists_side_lift
    (hval : ∀ i e a (he : (e, a) ∈ (s i).family.total),
      v (value (s i) ⟨(e, a), he⟩) = value x ⟨_, (mem_total_face_iff x s hs i e a).1 he⟩)
    (hagree : ∀ i j a a', TopologicalSimplex.map (SimplexCategory.δ i) a =
        TopologicalSimplex.map (SimplexCategory.δ j) a' →
      (s i).SameFieldMember a (s j) a') :
    ∃ g₀ : C(side x.family, D.Value), (∀ z, v (g₀ z) = value x z.1) ∧
      ∀ i (z : side x.family) (a : TopologicalSimplex q)
        (_ : TopologicalSimplex.map (SimplexCategory.δ i) a = z.1.1.2)
        (he : (z.1.1.1, a) ∈ (s i).family.total),
        g₀ z = value (s i) ⟨_, he⟩ := by
  choose sel hsel using fun z : side x.family => z.2
  choose pre hpre using fun z : side x.family =>
    TopologicalSimplex.exists_map_δ_eq (sel z) z.1.1.2 (hsel z)
  have hpm : ∀ z, (z.1.1.1, pre z) ∈ (s (sel z)).family.total := fun z =>
    (mem_total_face_iff x s hs _ _ _).2 (by rw [hpre z]; exact z.1.2)
  have hagree' : ∀ (z : side x.family) (i : Fin (q + 2)) (a : TopologicalSimplex q)
      (_ : TopologicalSimplex.map (SimplexCategory.δ i) a = z.1.1.2)
      (he : (z.1.1.1, a) ∈ (s i).family.total),
      value (s (sel z)) ⟨_, hpm z⟩ = value (s i) ⟨_, he⟩ := fun z i a ha he =>
    (hagree (sel z) i _ a ((hpre z).trans ha.symm)).2 _ _ _
  let C : Fin (q + 2) → Set (side x.family) := fun i => {z | z.1.1.2.1 i = 0}
  have hcont : Continuous fun z => value (s (sel z)) ⟨_, hpm z⟩ := by
    refine (locallyFinite_of_finite C).continuous
      (iUnion_eq_univ_iff.2 fun z => ⟨sel z, hsel z⟩)
      (fun i => isClosed_eq ((continuous_apply i).comp (continuous_subtype_val.comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))))
        continuous_const) fun i => ?_
    rw [continuousOn_iff_continuous_domRestrict]
    let pr : C i → TopologicalSimplex q := fun z => ⟨fun k => z.1.1.1.2.1 (i.succAbove k),
      fun k => z.1.1.1.2.2.1 _, by
        have h := z.1.1.1.2.2.2
        rwa [Fin.sum_univ_succAbove _ i, show z.1.1.1.2.1 i = 0 from z.2, zero_add] at h⟩
    have hprc : Continuous pr := Continuous.subtype_mk (continuous_pi fun k =>
      (continuous_apply (i.succAbove k)).comp (continuous_subtype_val.comp (continuous_snd.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp
          (continuous_subtype_val (p := (· ∈ C i)))))))) _
    have hpr : ∀ z : C i, TopologicalSimplex.map (SimplexCategory.δ i) (pr z) = z.1.1.1.2 :=
      fun z => by
        refine Subtype.ext ((TopologicalSimplex.map_δ_apply i _).trans ?_)
        conv_rhs => rw [← Fin.insertNth_self_removeNth i z.1.1.1.2.1,
          show z.1.1.1.2.1 i = 0 from z.2]
        rfl
    have hm : ∀ z : C i, (z.1.1.1.1, pr z) ∈ (s i).family.total := fun z =>
      (mem_total_face_iff x s hs _ _ _).2 (by rw [hpr z]; exact z.1.1.2)
    exact (((s i).str : TangentField D _).continuous_value.comp
      (((continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
        continuous_subtype_val))).prodMk hprc).subtype_mk hm)).congr
          fun z => (hagree' z.1 i (pr z) (hpr z) (hm z)).symm
  refine ⟨⟨_, hcont⟩, fun z => ?_, fun i z a ha he => hagree' z i a ha he⟩
  refine (hval (sel z) _ _ (hpm z)).trans (congrArg (value x) (Subtype.ext (Prod.ext rfl ?_)))
  exact hpre z

end

variable (hv' : ∀ W x, E.IsAdmissible W (v x) → D.IsAdmissible W x) (hp : HasCubeLifts v)

include hv' hp in
/-- A family with fields lifts along a map of values with cube lifts, extending any lift given on
the boundary. -/
theorem hasLiftingProperty_boundary_fieldBordMap (d : CobordismLow.Local.Index n) (l : ℕ) :
    HasLiftingProperty (∂Δ[l] : (Δ[l] : SSet.{0}).Subcomplex).ι
      ((fieldBordMap v hv).app d) := by
  refine ⟨fun {t τ} sq => ⟨?_⟩⟩
  let x : StructuredFamily (fieldStructure E) (Bridge.toCanonGamma.obj d.1).card
      (fun i => (d.2.unop i).len) ⦋l⦌ := SSet.yonedaEquiv τ
  let g : C(x.family.total, E.Value) :=
    ⟨value x, (x.str : TangentField E x.family.total).continuous_value⟩
  let mk : (c : C(x.family.total, D.Value)) → (∀ p, v (c p) = g p) →
      StructuredFamily (fieldStructure D) (Bridge.toCanonGamma.obj d.1).card
        (fun i => (d.2.unop i).len) ⦋l⦌ := fun c hc =>
    ⟨x.family, ({ value := c
                  continuous_value := c.continuous
                  isAdmissible := fun p => hv' _ _ (by
                    rw [hc p]
                    exact (x.str : TangentField E x.family.total).isAdmissible p) } :
      TangentField D x.family.total)⟩
  have right : ∀ (c : C(x.family.total, D.Value)) (hc : ∀ p, v (c p) = g p),
      SSet.yonedaEquiv.symm (mk c hc) ≫ (fieldBordMap v hv).app d = τ := fun c hc => by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp]
    exact (congrArg _ (Equiv.apply_symm_apply _ _)).trans
      (StructuredFamily.eq_of_value_eq (y := x) rfl fun p hp hp' => hc ⟨p, hp⟩)
  cases l with
  | zero =>
    have := WeakEquivalence.isEmpty_simplexBoundary_zero
    have : IsEmpty (side x.family) := ⟨fun z => isEmptyElim
      (⟨z.1.1.2, z.2⟩ : WeakEquivalence.simplexBoundary 0)⟩
    obtain ⟨c, -, hcv⟩ := exists_value_lift hp x.family g
      ⟨fun z => isEmptyElim z, continuous_of_discreteTopology⟩ fun z => isEmptyElim z
    exact ⟨_, SSet.boundary.hom_ext₀, right c hcv⟩
  | succ q =>
    let s : Fin (q + 2) → StructuredFamily (fieldStructure D) (Bridge.toCanonGamma.obj d.1).card
        (fun i => (d.2.unop i).len) ⦋q⦌ := fun i => SSet.yonedaEquiv (SSet.boundary.ι i ≫ t)
    have hs : ∀ i, CobordismLow.Opens.mapValue v (s i)
        (fun p => hv _ _ (((s i).str : TangentField D _).isAdmissible p)) =
          x.reindex some (fun _ => OrderHom.id) (SimplexCategory.δ i) := fun i => by
      have e := congrArg (fun φ => SSet.yonedaEquiv (SSet.boundary.ι i ≫ φ)) sq.w
      simp only [SSet.boundary.ι_ι_assoc, SSet.stdSimplex.yonedaEquiv_δ_comp] at e
      rw [← Category.assoc, SSet.yonedaEquiv_comp] at e
      exact e
    have hf : ∀ i, (s i).family =
        x.family.reindex some (fun _ => OrderHom.id) (SimplexCategory.δ i) :=
      fun i => congrArg Sigma.fst (hs i)
    obtain ⟨g₀, hg₀, hface⟩ := exists_side_lift x s hf (fun i e a he =>
      (StructuredFamily.value_congr (hs i) (p := (e, a)) he (show (e, a) ∈
          (x.family.reindex some (fun _ => OrderHom.id) (SimplexCategory.δ i)).total from
            hf i ▸ he)).trans
        ((StructuredFamily.sameFieldMember_reindex x (SimplexCategory.δ i) a).2 e _ _))
      fun i j a a' h => sameFieldMember_boundary t i j a a' h
    obtain ⟨c, hc, hcv⟩ := exists_value_lift hp x.family g g₀ hg₀
    refine ⟨_, SSet.boundary.hom_ext fun i => SSet.yonedaEquiv.injective ?_, right c hcv⟩
    rw [SSet.boundary.ι_ι_assoc, SSet.stdSimplex.yonedaEquiv_δ_comp]
    refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_
    refine StructuredFamily.eq_of_value_eq
      (x := (mk c hcv).reindex some (fun _ => OrderHom.id) (SimplexCategory.δ i)) (y := s i)
      (hf i).symm fun p hp hp' => ?_
    have hp₀ := (mem_total_face_iff x s hf i p.1 p.2).1 hp'
    let z : side x.family := ⟨⟨_, hp₀⟩, i, TopologicalSimplex.map_δ_self i p.2⟩
    exact ((StructuredFamily.sameFieldMember_reindex (mk c hcv) (SimplexCategory.δ i) p.2).2 p.1 hp
      hp₀).trans ((hc z).trans (hface i z p.2 rfl hp'))

include hv' hp in
/-- **Cube lifts give weak equivalences.** A map of values that keeps and reflects admissibility
and has cube lifts induces weak equivalences of bordisms with fields at every index. -/
theorem isWeakEquivalence_fieldBordMap_of_hasCubeLifts (d : CobordismLow.Local.Index n) :
    HigherCat.IsWeakEquivalence ((fieldBordMap v hv).app d) := by
  obtain ⟨g, hg, ⟨H⟩⟩ := InfinityCat.exists_section_of_hasLiftingProperty_boundary
    ((fieldBordMap v hv).app d) (hasLiftingProperty_boundary_fieldBordMap hv' hp d)
  exact isWeakEquivalence_of_homotopyInverse _ g (HomotopyClass.mk_eq_of_homotopy H)
    (congrArg HomotopyClass.mk hg)

end CobordismProgram.BaseChange
