import Canon.Bridge.Proofs.InfinityCat.IndCompletion.YonedaInputs
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedInitial
import Canon.Lemmas.InfinityCat.EvalAtEdge
import Canon.Lemmas.InfinityCat.OppositeProducts
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.InfinityCat.TwistedArrow.Copy

/-!
# The universal elements along an edge

For a Yoneda embedding `j` and an edge `i : c ⟶ a`, the identities of `a` and of `c` have edges to
`i` among the twisted arrows.  So the universal elements `η` satisfy
`(j a)(i) ∘ η a = (j i) c ∘ η c` in the homotopy category of spaces.

See more: Lurie, *Higher topos theory*, Lemma 5.1.5.2.

## Main results

* `InfinityFoundations.exists_universalElements`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

/-- In a transformation from a constant map, the components differ by the images of edges. -/
theorem homotopyHom_component_comp_map {K X : SSet.{u}} [Quasicategory X] {ψ : K ⟶ X}
    {x : X _⦋0⦌} (h : K ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ h = SSet.const x) (h₁ : ι₁ ≫ h = ψ) {v w : K _⦋0⦌}
    (ε : SSet.Edge v w) (a : SSet.Edge x (ψ.app _ v))
    (ha : a.edge = (MapEdge.component h h₀ h₁ v).edge) (b : SSet.Edge x (ψ.app _ w))
    (hb : b.edge = (MapEdge.component h h₀ h₁ w).edge) :
    homotopyHom a ≫ homotopyHom (ε.map ψ) = homotopyHom b := by
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq
    (homotopyHom (MapEdge.component h h₀ h₁ v) ≫ homotopyHom (ε.map ψ))
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ d).2 hd.symm
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff (ε.map (SSet.const x))
    (MapEdge.component h h₀ h₁ w) d).2 ((homMk_component_square h h₀ h₁ ε).symm.trans hd.symm)
  let d' : SSet.Edge x (ψ.app _ w) := d.ofEq (SSet.const_app_vertex x v) rfl
  refine (HomotopyCategory.homMk_comp_homMk
    (s.ofEq (f₀₁ := a) (f₁₂ := ε.map ψ) (f₀₂ := d') ha.symm rfl rfl).toTruncated).trans ?_
  refine (HomotopyCategory.homMk_comp_homMk
    (t.ofEq (f₀₁ := SSet.Edge.id x) (f₁₂ := b) (f₀₂ := d') (const_app_one x ε.edge) hb.symm
      rfl).toTruncated).symm.trans ?_
  exact (congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans (Category.id_comp _)

end InfinityCat

namespace SSet.TwistedArrow

open SimplexCategory

variable {C : SSet.{u}}

/-- An edge `i : c ⟶ a` is an edge of twisted arrows from the identity of `a` and one from the
identity of `c`, with a common end; they lie over `(i, 𝟙 a)` and `(𝟙 c, i)`. -/
theorem exists_edges_idArrow {a c : C _⦋0⦌} (i : SSet.Edge c a) :
    ∃ (w : (edgewiseSubdivision.obj C) _⦋0⦌) (ε₁ : SSet.Edge (idArrow a) w)
      (ε₂ : SSet.Edge (idArrow c) w),
      C.twistedDiagonal.app _ ε₁.edge =
          ((InfinityCat.oppositeEdge i).edge, (SSet.Edge.id a).edge) ∧
        C.twistedDiagonal.app _ ε₂.edge =
          ((InfinityCat.oppositeEdge (SSet.Edge.id c)).edge, i.edge) := by
  let f : ℕ → (edgewise.obj ⦋1⦌ ⟶ ⦋1⦌) := fun t =>
    SimplexCategory.mkHom ⟨fun p => if (p : ℕ) ≤ t then 0 else 1, fun p q h => by
      have : (p : ℕ) ≤ (q : ℕ) := h
      dsimp only
      split_ifs <;> first
        | exact le_rfl
        | exact Fin.zero_le _
        | (exfalso; omega)⟩
  let T : ℕ → (edgewiseSubdivision.obj C) _⦋1⦌ := fun t => C.map (f t).op i.edge
  have hδ : ∀ t (k : Fin 2) (g : edgewise.obj ⦋0⦌ ⟶ ⦋1⦌),
      edgewise.map (SimplexCategory.δ k) ≫ f t = g →
        (edgewiseSubdivision.obj C).δ k (T t) = C.map g.op i.edge := fun t k g hg =>
    (C.map_comp_apply _ _ _).symm.trans (congrArg (fun φ => C.map φ i.edge)
      (op_comp.symm.trans (congrArg Quiver.Hom.op hg)))
  have hval : ∀ t (k : Fin 2), (edgewise.map (SimplexCategory.δ k) ≫ f t).toOrderHom
        (leftCopy (m := ⦋0⦌) 0) = (if (1 : ℕ) - ((k.succAbove 0 : Fin 2) : ℕ) ≤ t then 0 else 1) ∧
      (edgewise.map (SimplexCategory.δ k) ≫ f t).toOrderHom
        (rightCopy (m := ⦋0⦌) 0) =
          (if (2 : ℕ) + ((k.succAbove 0 : Fin 2) : ℕ) ≤ t then 0 else 1) := fun t k => by
    constructor
    · refine (congrArg (f t).toOrderHom (edgewise_map_leftCopy (SimplexCategory.δ k) _)).trans ?_
      exact congrArg (fun p : ℕ => if p ≤ t then (0 : Fin 2) else 1) (leftCopy_val _)
    · refine (congrArg (f t).toOrderHom (edgewise_map_rightCopy (SimplexCategory.δ k) _)).trans ?_
      exact congrArg (fun p : ℕ => if p ≤ t then (0 : Fin 2) else 1) (rightCopy_val _)
  have hext : ∀ g g' : edgewise.obj ⦋0⦌ ⟶ ⦋1⦌,
      g.toOrderHom (leftCopy (m := ⦋0⦌) 0) = g'.toOrderHom (leftCopy (m := ⦋0⦌) 0) →
      g.toOrderHom (rightCopy (m := ⦋0⦌) 0) = g'.toOrderHom (rightCopy (m := ⦋0⦌) 0) →
        g = g' := fun g g' h₀ h₁ => by
    ext p : 3
    rcases exists_copy (m := ⦋0⦌) p with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;>
      obtain rfl : q = 0 := Subsingleton.elim (α := Fin 1) _ _
    · exact h₀
    · exact h₁
  have hconst : ∀ b : Fin 2, C.map ((edgewise.obj ⦋0⦌).const ⦋1⦌ b).op i.edge =
      idArrow (if b = 0 then c else a) := fun b => by
    fin_cases b
    · refine Eq.trans ?_ (congrArg (C.map _) i.src_eq)
      refine Eq.trans ?_ (C.map_comp_apply _ _ _)
      exact congrArg (fun φ => C.map φ i.edge) (congrArg Quiver.Hom.op
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))))
    · refine Eq.trans ?_ (congrArg (C.map _) i.tgt_eq)
      refine Eq.trans ?_ (C.map_comp_apply _ _ _)
      exact congrArg (fun φ => C.map φ i.edge) (congrArg Quiver.Hom.op
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))))
  have hsrc₁ : (edgewiseSubdivision.obj C).δ 1 (T 0) = idArrow a :=
    (hδ 0 1 _ (hext _ ((edgewise.obj ⦋0⦌).const ⦋1⦌ 1) ((hval 0 1).1.trans rfl)
      ((hval 0 1).2.trans rfl))).trans (hconst 1)
  have hsrc₂ : (edgewiseSubdivision.obj C).δ 1 (T 2) = idArrow c :=
    (hδ 2 1 _ (hext _ ((edgewise.obj ⦋0⦌).const ⦋1⦌ 0) ((hval 2 1).1.trans rfl)
      ((hval 2 1).2.trans rfl))).trans (hconst 0)
  have htgt : (edgewiseSubdivision.obj C).δ 0 (T 2) = (edgewiseSubdivision.obj C).δ 0 (T 0) :=
    (hδ 2 0 _ (hext _ (edgewise.map (SimplexCategory.δ 0) ≫ f 0)
      ((hval 2 0).1.trans (hval 0 0).1.symm) ((hval 2 0).2.trans (hval 0 0).2.symm))).trans
      (hδ 0 0 _ rfl).symm
  refine ⟨_, SSet.Edge.mk (T 0) hsrc₁ rfl, SSet.Edge.mk (T 2) hsrc₂ htgt, ?_, ?_⟩
  · refine Prod.ext (opObjEquiv.injective ?_) ?_
    · refine ((C.map_comp_apply _ _ i.edge).symm.trans ?_).trans (C.map_id_apply _ i.edge)
      refine congrArg (fun φ => C.map φ i.edge) (congrArg Quiver.Hom.op
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun p => ?_))))
      refine (congrArg (fun q : ℕ => if q ≤ 0 then (0 : Fin 2) else 1)
        (congrArg Fin.val (AugmentedSimplexCategory.inl'_eval _ _ p))).trans ?_
      fin_cases p <;> rfl
    · refine ((C.map_comp_apply _ _ i.edge).symm.trans ?_).trans
        (congrArg (C.map _) i.tgt_eq)
      refine Eq.trans ?_ (C.map_comp_apply _ _ _)
      refine congrArg (fun φ => C.map φ i.edge) (congrArg Quiver.Hom.op
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun p => ?_))))
      refine (congrArg (fun q : ℕ => if q ≤ 0 then (0 : Fin 2) else 1)
        (congrArg Fin.val (AugmentedSimplexCategory.inr'_eval _ _ p))).trans ?_
      fin_cases p <;> rfl
  · refine Prod.ext (opObjEquiv.injective ?_) ?_
    · refine ((C.map_comp_apply _ _ i.edge).symm.trans ?_).trans
        (congrArg (C.map _) i.src_eq)
      refine Eq.trans ?_ (C.map_comp_apply _ _ _)
      refine congrArg (fun φ => C.map φ i.edge) (congrArg Quiver.Hom.op
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun p => ?_))))
      refine (congrArg (fun q : ℕ => if q ≤ 2 then (0 : Fin 2) else 1)
        (congrArg Fin.val (AugmentedSimplexCategory.inl'_eval _ _ p))).trans ?_
      fin_cases p <;> rfl
    · refine ((C.map_comp_apply _ _ i.edge).symm.trans ?_).trans (C.map_id_apply _ i.edge)
      refine congrArg (fun φ => C.map φ i.edge) (congrArg Quiver.Hom.op
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun p => ?_))))
      refine (congrArg (fun q : ℕ => if q ≤ 2 then (0 : Fin 2) else 1)
        (congrArg Fin.val (AugmentedSimplexCategory.inr'_eval _ _ p))).trans ?_
      fin_cases p <;> rfl

end SSet.TwistedArrow

namespace InfinityFoundations

open InfinityCat

variable {C : SSet.{w + 1}} [Quasicategory C]

/-- A Yoneda embedding has universal elements that agree along every edge, if there are colimits
along the inclusions of vertices. -/
theorem exists_universalElements_of_hasColimitsAlong {j : C ⟶ presheaves.{w} C}
    [Quasicategory kanComplexNerve.{w}] (hj : IsYonedaEmbedding j)
    (hcol : ∀ (x : C.op _⦋0⦌) (F : (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w}),
      KanExtensions.HasColimitsAlong (SSet.const x) F) :
    ∃ η : ∀ c : C _⦋0⦌, SSet.Edge kanComplexNerve.point.{w}
        ((evalAt kanComplexNerve.{w} (opObjEquiv.symm c)).app _ (j.app _ c)),
      (∀ c, IsUniversalArrow (evalAt kanComplexNerve.{w} (opObjEquiv.symm c)) (η c)) ∧
      ∀ (a c : C _⦋0⦌) (i : SSet.Edge c a),
        homotopyHom (η a) ≫ homotopyHom (MapEdge.component
            (evalAtEdge kanComplexNerve.{w} (oppositeEdge i))
            (ι₀_evalAtEdge _ _) (ι₁_evalAtEdge _ _) (j.app _ a)) =
          homotopyHom (η c) ≫
            homotopyHom ((i.map j).map (evalAt kanComplexNerve.{w} (opObjEquiv.symm c))) := by
  obtain ⟨hl, χ, hχ⟩ := hj
  let q : edgewiseSubdivision.obj C ⟶ altSliceUnder kanComplexNerve.point.{w} :=
    χ ≫ pullback.snd _ _
  let π : altSliceUnder kanComplexNerve.point.{w} ⟶ kanComplexNerve.{w} :=
    altSlice.forget _
  have hq : q ≫ π = C.twistedDiagonal ≫ adjointFunctor j := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← hχ.1, Category.assoc]
    exact congrArg (χ ≫ ·) pullback.condition.symm
  choose η hη hu using fun c : C _⦋0⦌ =>
    let ⟨hm, hi⟩ := isStronglyInitial_classified_target hl hχ (opObjEquiv.symm c)
    exists_universalArrow_evalAt_of_isStronglyInitial hm hi (hcol _)
      fun k z θ ↦ isColimitCylinder_of_isWeakEquivalence_points k z θ
  refine ⟨η, hu, fun a c i => ?_⟩
  obtain ⟨w, ε₁, ε₂, h₁, h₂⟩ := TwistedArrow.exists_edges_idArrow i
  obtain ⟨τ, hτ₀, hτ⟩ := altSliceUnder.exists_mk_eq (𝟙 (altSliceUnder kanComplexNerve.point.{w}))
  have hτ₁ : ι₁ ≫ τ = π := by
    rw [← altSliceUnder.mk_forget τ hτ₀, hτ]
    exact Category.id_comp _
  have hv : ∀ b : C _⦋0⦌, π.app _ (q.app _ (TwistedArrow.idArrow b)) =
      (evalAt kanComplexNerve.{w} (opObjEquiv.symm b)).app _ (j.app _ b) := fun b => by
    refine (congrArg (fun φ : edgewiseSubdivision.obj C ⟶ _ =>
      φ.app _ (TwistedArrow.idArrow b)) hq).trans ?_
    refine (congrArg ((adjointFunctor j).app _) ((TwistedArrow.twistedDiagonal_idArrow b).trans
      (show (opObjEquiv.symm b, b) = (lift (SSet.const (opObjEquiv.symm b)) (𝟙 C)).app _ b from
        Prod.ext (SSet.const_app_vertex (opObjEquiv.symm b) b).symm rfl))).trans ?_
    exact congrArg (fun φ : C ⟶ _ => φ.app _ b) (lift_const_adjointFunctor j (opObjEquiv.symm b))
  have hcomp : ∀ b, (η b).edge =
      (MapEdge.component τ hτ₀ hτ₁ (q.app _ (TwistedArrow.idArrow b))).edge := fun b => by
    refine SSet.yonedaEquiv.symm.injective ((hη b).symm.trans ?_)
    refine Eq.trans ?_ (SSet.yonedaEquiv.symm_apply_apply _).symm
    rw [← altSliceUnder.edge_mk τ hτ₀, hτ]
    rfl
  let z : SSet.Edge kanComplexNerve.point.{w} (π.app _ (q.app _ w)) :=
    (MapEdge.component τ hτ₀ hτ₁ (q.app _ w)).ofEq (SSet.const_app_vertex _ _) rfl
  have key : ∀ (b : C _⦋0⦌) (ε : SSet.Edge (TwistedArrow.idArrow b) w),
      homotopyHom ((η b).ofEq rfl (hv b).symm) ≫ homotopyHom ((ε.map q).map π) = homotopyHom z :=
    fun b ε => homotopyHom_component_comp_map τ hτ₀ hτ₁ (ε.map q) _ (hcomp b) z rfl
  have e₁ : ((ε₁.map q).map π).edge = (MapEdge.component
      (evalAtEdge kanComplexNerve.{w} (oppositeEdge i))
      (ι₀_evalAtEdge _ _) (ι₁_evalAtEdge _ _) (j.app _ a)).edge := by
    refine Eq.trans ?_ (component_evalAtEdge _ (oppositeEdge i) (j.app _ a)).symm
    refine (congrArg (fun φ : edgewiseSubdivision.obj C ⟶ _ => φ.app _ ε₁.edge) hq).trans ?_
    refine (congrArg ((adjointFunctor j).app _)
      (h₁.trans (show ((oppositeEdge i).edge, (SSet.Edge.id a).edge) =
          (lift (𝟙 C.op) (SSet.const a)).app _ (oppositeEdge i).edge from
        Prod.ext rfl (const_app_one a (oppositeEdge i).edge).symm))).trans ?_
    exact congrArg (fun φ : C.op ⟶ _ => φ.app _ (oppositeEdge i).edge)
      (lift_adjointFunctor_const j a)
  have e₂ : ((ε₂.map q).map π).edge =
      ((i.map j).map (evalAt kanComplexNerve.{w} (opObjEquiv.symm c))).edge := by
    refine (congrArg (fun φ : edgewiseSubdivision.obj C ⟶ _ => φ.app _ ε₂.edge) hq).trans ?_
    refine (congrArg ((adjointFunctor j).app _)
      (h₂.trans (show ((oppositeEdge (SSet.Edge.id c)).edge, i.edge) =
          (lift (SSet.const (opObjEquiv.symm c)) (𝟙 C)).app _ i.edge from
        Prod.ext (Eq.trans (by simp [oppositeEdge, op_σ])
          (const_app_one (opObjEquiv.symm c) i.edge).symm) rfl))).trans ?_
    exact congrArg (fun φ : C ⟶ _ => φ.app _ i.edge) (lift_const_adjointFunctor j _)
  have hw : π.app _ (q.app _ w) =
      (evalAt kanComplexNerve.{w} (opObjEquiv.symm c)).app _ (j.app _ a) := by
    refine ((ε₂.map q).map π).tgt_eq.symm.trans (Eq.trans ?_
      ((i.map j).map (evalAt kanComplexNerve.{w} (opObjEquiv.symm c))).tgt_eq)
    exact congrArg (kanComplexNerve.{w}.map (SimplexCategory.δ 0).op) e₂
  have h := (key a ε₁).trans (key c ε₂).symm
  have cast : ∀ {x y t t' : kanComplexNerve.{w} _⦋0⦌} (hy : y = x) (ht : t = t')
      (η₀ : SSet.Edge kanComplexNerve.point.{w} x) (e : SSet.Edge y t) (e' : SSet.Edge x t'),
      e.edge = e'.edge →
        (homotopyHom (η₀.ofEq rfl hy.symm) ≫ homotopyHom e) ≫
          eqToHom (congrArg homotopyObj ht) = homotopyHom η₀ ≫ homotopyHom e' := by
    intro x y t t' hy ht η₀ e e' he
    subst hy ht
    rw [show e = e' from SSet.Edge.ext he]
    exact Category.comp_id _
  exact (cast (hv a) hw (η a) _ _ e₁).symm.trans
    ((congrArg (· ≫ _) h).trans (cast (hv c) hw (η c) _ _ e₂))

/-- A Yoneda embedding of a small quasicategory has universal elements that agree along every
edge. -/
theorem exists_universalElements [∀ n, Small.{w} (C.obj n)] {j : C ⟶ presheaves.{w} C}
    [Quasicategory kanComplexNerve.{w}] (hj : IsYonedaEmbedding j) :
    ∃ η : ∀ c : C _⦋0⦌, SSet.Edge kanComplexNerve.point.{w}
        ((evalAt kanComplexNerve.{w} (opObjEquiv.symm c)).app _ (j.app _ c)),
      (∀ c, IsUniversalArrow (evalAt kanComplexNerve.{w} (opObjEquiv.symm c)) (η c)) ∧
      ∀ (a c : C _⦋0⦌) (i : SSet.Edge c a),
        homotopyHom (η a) ≫ homotopyHom (MapEdge.component
            (evalAtEdge kanComplexNerve.{w} (oppositeEdge i))
            (ι₀_evalAtEdge _ _) (ι₁_evalAtEdge _ _) (j.app _ a)) =
          homotopyHom (η c) ≫
            homotopyHom ((i.map j).map (evalAt kanComplexNerve.{w} (opObjEquiv.symm c))) :=
  exists_universalElements_of_hasColimitsAlong hj fun _ => hasColimitsAlong_vertex _

end InfinityFoundations

end
