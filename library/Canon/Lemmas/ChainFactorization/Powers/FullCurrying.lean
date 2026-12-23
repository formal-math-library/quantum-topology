/-
Currying sections into marked powers, with nothing prescribed.
-/
import Canon.Lemmas.ChainFactorization.Powers.Currying
import Canon.Lemmas.InfinityCat.SectionKan.Sections

/-!
# Currying sections into powers

Let `c : L ⟶ N(Fin_*)` and let `N` and `M` be sets of edges of `L` and `O` with all degenerate
edges.  The maps on `L ⊗ O` over the pairing that send pairs of marked edges to coCartesian edges
are, by currying, the sections over `c` of the marked power that send `N` to coCartesian edges,
and those on `O` alone over the slice of the pairing at a point are the fibre of the marked power
over it (Lurie, *Higher algebra*, 2.2.5.3).

## Main results

* `FieldTheoryResults.DefectTriple.exists_fullCurrying_isIso`
* `FieldTheoryResults.DefectTriple.exists_fibreCurrying_isIso`
* `FieldTheoryResults.DefectTriple.curried_hom_ext`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

section Sections

variable {X K S T : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S} {P : Set (((ihom K).obj X) _⦋0⦌)}

/-- The universal family of sections lies over the given map. -/
theorem uncurry_fullSections_comp :
    uncurry (fullSections q v P).ι ≫ q = fst _ _ ≫ v := by
  rw [← uncurry_sections_comp (Subcomplex.homOfLE
      (inf_le_left : fullSections q v P ≤ sections q v)),
    Subcomplex.homOfLE_ι]

/-- A family of maps over the given one with members in `P` is a family of sections. -/
theorem range_curry_le_fullSections (f : K ⊗ T ⟶ X) (hv : f ≫ q = fst K T ≫ v)
    (hP : ∀ t, homVertexEquiv K X (lift (𝟙 K) (SSet.const t) ≫ f) ∈ P) :
    Subcomplex.range (curry f) ≤ fullSections q v P := by
  refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun t => ?_)
  · rw [← curry_natural_right, hv, Monadicity.curry_fst_eq_const]
  · refine Set.mem_of_eq_of_mem ?_ (hP t)
    rw [← Equiv.symm_apply_eq, homVertexEquiv_symm_app_eq_lift_comp_uncurry, uncurry_curry]

/-- The members of a family of sections are in `P`. -/
theorem fullSections_vertex (y : (fullSections q v P : SSet.{u}) _⦋0⦌) :
    homVertexEquiv K X (lift (𝟙 K) (SSet.const y) ≫ uncurry (fullSections q v P).ι) ∈ P := by
  refine Set.mem_of_eq_of_mem ?_ ((vertex_mem_fullSubcomplex_iff _).1 y.2.2)
  rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry, Equiv.apply_symm_apply]
  rfl

end Sections

variable {O L V T : SSet.{u}} {q : V ⟶ NFin.{u}} {β : O ⊗ NFin.{u} ⟶ NFin.{u}}
  {M : Set (O _⦋1⦌)} {c : L ⟶ NFin.{u}} {N : Set (L _⦋1⦌)}

variable (q β M c N) in
/-- The maps of two variables over the pairing that send marked pairs to coCartesian edges. -/
abbrev pairSections : ((ihom (L ⊗ O)).obj V).Subcomplex :=
  fullSections q (curriedBase β c) {x | ∀ e ∈ N, ∀ e' ∈ M,
    IsCoCartesianEdge q (((homVertexEquiv (L ⊗ O) V).symm x).app (op ⦋1⦌) (e, e'))}

variable (q β M c N) in
/-- The sections of the marked power that send marked edges to coCartesian edges. -/
abbrev curriedSections : ((ihom L).obj (markedPowers q β M : SSet.{u})).Subcomplex :=
  fullSections (markedPowers.proj q β M) c {x | ∀ e ∈ N,
    IsCoCartesianEdge (markedPowers.proj q β M) (((homVertexEquiv L _).symm x).app (op ⦋1⦌) e)}

/-- Families of sections of the marked power with the same values are equal. -/
theorem curried_hom_ext {P : Set (((ihom L).obj (markedPowers q β M : SSet.{u})) _⦋0⦌)}
    {a b : T ⟶ (fullSections (markedPowers.proj q β M) c P : SSet.{u})}
    (h : powerVariables L O T ≫ O ◁ (uncurry (a ≫ Subfunctor.ι _) ≫ (markedPowers q β M).ι) ≫
        powers.eval q β =
      powerVariables L O T ≫ O ◁ (uncurry (b ≫ Subfunctor.ι _) ≫ (markedPowers q β M).ι) ≫
        powers.eval q β) : a = b := by
  rw [← cancel_mono (Subfunctor.ι _)]
  apply uncurry_injective
  refine (cancel_mono (markedPowers q β M).ι).1 (powers_hom_ext ?_ ?_)
  · rw [Category.assoc, Category.assoc, uncurry_natural_left, uncurry_natural_left,
      Category.assoc, Category.assoc]
    show L ◁ a ≫ uncurry _ ≫ markedPowers.proj q β M =
      L ◁ b ≫ uncurry _ ≫ markedPowers.proj q β M
    rw [uncurry_fullSections_comp, whiskerLeft_fst_assoc, whiskerLeft_fst_assoc]
  · have e : pairVariables L O T ≫ powerVariables L O T = 𝟙 _ := by
      ext d t <;> rfl
    have h' := congrArg (pairVariables L O T ≫ ·) h
    simp only [← Category.assoc (pairVariables L O T), e, Category.id_comp] at h'
    exact h'

/-- Families of objects of the marked power over one point with the same values are equal. -/
theorem fibrePowers_hom_ext {z : NFin.{u} _⦋0⦌}
    {a b : T ⟶ (fibre (markedPowers.proj q β M) z : SSet.{u})}
    (h : O ◁ (a ≫ Subfunctor.ι _ ≫ (markedPowers q β M).ι) ≫ powers.eval q β =
      O ◁ (b ≫ Subfunctor.ι _ ≫ (markedPowers q β M).ι) ≫ powers.eval q β) : a = b := by
  rw [← cancel_mono (Subfunctor.ι _), ← cancel_mono (markedPowers q β M).ι, Category.assoc,
    Category.assoc]
  refine powers_hom_ext ?_ h
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  show a ≫ (fibre _ z).ι ≫ markedPowers.proj q β M = b ≫ (fibre _ z).ι ≫ markedPowers.proj q β M
  rw [fibre_ι_comp, comp_const, comp_const]

/-- **Currying into the marked power is an isomorphism of sections.** -/
theorem exists_fullCurrying_isIso (hq : IsCoCartesianFibration q)
    (hN : ∀ x, L.σ 0 x ∈ N) (hM : ∀ o, O.σ 0 o ∈ M) :
    ∃ φ : (pairSections q β M c N : SSet.{u}) ⟶ (curriedSections q β M c N : SSet.{u}),
      powerVariables L O _ ≫ O ◁ (uncurry (φ ≫ Subfunctor.ι _) ≫ (markedPowers q β M).ι) ≫
          powers.eval q β = uncurry (pairSections q β M c N).ι ∧ IsIso φ := by
  let E := powers.eval q β
  let Y := curriedSections q β M c N
  let X := pairSections q β M c N
  let U' : L ⊗ (Y : SSet.{u}) ⟶ (markedPowers q β M : SSet.{u}) := uncurry Y.ι
  let U : (L ⊗ O) ⊗ (X : SSet.{u}) ⟶ V := uncurry X.ι
  obtain ⟨l, hl, hlE⟩ := exists_powers_hom q β (fst L (X : SSet.{u}) ≫ c)
    (pairVariables L O _ ≫ U) (by
      rw [Category.assoc, uncurry_fullSections_comp]
      ext d t
      rfl)
  have hlE' : ∀ {d : SimplexCategoryᵒᵖ} (o : O.obj d) (z : (L ⊗ (X : SSet.{u})).obj d),
      E.app d (o, l.app d z) = U.app d ((z.1, o), z.2) := fun {d} o z =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hlE d)
      ((o, z) : (O ⊗ (L ⊗ (X : SSet.{u}))).obj d) :)
  have hUP : ∀ (y : (X : SSet.{u}) _⦋0⦌), ∀ e ∈ N, ∀ e' ∈ M,
      IsCoCartesianEdge q (U.app _ ((e, e'), (X : SSet.{u}).σ 0 y)) := fun y e he e' he' => by
    have h := fullSections_vertex y e he e' he'
    rw [Equiv.symm_apply_apply] at h
    refine Eq.mp ?_ h
    exact congrArg (fun z => IsCoCartesianEdge q (U.app _ ((e, e'), z)))
      (const_app_one (A := L ⊗ O) y ((e, e') : (L ⊗ O) _⦋1⦌))
  let l' : L ⊗ (X : SSet.{u}) ⟶ (markedPowers q β M : SSet.{u}) :=
    Subcomplex.lift l (range_le_fullSubcomplex l fun z e he => by
      obtain ⟨x, y⟩ := z
      refine (congrArg (IsCoCartesianEdge q) ?_).mpr (hUP y _ (hN x) e he)
      refine Eq.trans ?_ (hlE' e ((L.σ 0 x, (X : SSet.{u}).σ 0 y) :))
      exact congrArg (fun w => E.app _ (e, w)) (σ_naturality_apply l 0 _).symm)
  let φ : (X : SSet.{u}) ⟶ (Y : SSet.{u}) := Subcomplex.lift (curry l')
    (range_curry_le_fullSections l' hl fun y e he => by
      rw [Equiv.symm_apply_apply]
      refine (isCoCartesianEdge_markedPowers_iff hq _).2 fun o => ?_
      refine (congrArg (IsCoCartesianEdge q) ?_).mpr (hUP y e he _ (hM o))
      refine (hlE' _ _).trans (congrArg (fun z => U.app _ ((e, O.σ 0 o), z)) ?_)
      exact const_app_one y _)
  let f : (L ⊗ O) ⊗ (Y : SSet.{u}) ⟶ V :=
    powerVariables L O _ ≫ O ◁ (U' ≫ (markedPowers q β M).ι) ≫ E
  let ψ : (Y : SSet.{u}) ⟶ (X : SSet.{u}) := Subcomplex.lift (curry f)
    (range_curry_le_fullSections f (by
      simp only [f, E]
      rw [Category.assoc, Category.assoc, powers.eval_comp,
        ← MonoidalCategory.whiskerLeft_comp_assoc,
        show (U' ≫ (markedPowers q β M).ι) ≫ powers.proj q β = fst _ _ ≫ c from
          (Category.assoc _ _ _).trans uncurry_fullSections_comp,
        curriedBase, powerVariables, lift_whiskerLeft_assoc]
      ext d t
      rfl) fun y e he e' he' => by
      rw [Equiv.symm_apply_apply]
      let w : (markedPowers q β M : SSet.{u}) _⦋1⦌ := (lift (𝟙 L) (SSet.const y) ≫ U').app _ e
      have h := fullSections_vertex y e he
      rw [Equiv.symm_apply_apply] at h
      have hw := (isCoCartesianEdge_markedPowers_iff hq w).1 h
      refine Eq.mp ?_ (isCoCartesianEdge_eval_of_left hq.1
        ((vertex_mem_fullSubcomplex_iff _).1 ((markedPowers q β M : SSet.{u}).δ 1 w).2 e' he')
        (hw (O.δ 0 e')))
      rfl)
  have hφ : uncurry (φ ≫ Y.ι) = l' := by rw [Subcomplex.lift_ι, uncurry_curry]
  have hψ : uncurry (ψ ≫ X.ι) = f := by rw [Subcomplex.lift_ι, uncurry_curry]
  have hφf : powerVariables L O _ ≫ O ◁ (uncurry (φ ≫ Y.ι) ≫ (markedPowers q β M).ι) ≫ E = U := by
    rw [hφ, show l' ≫ (markedPowers q β M).ι = l from Subcomplex.lift_ι _ _]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, o⟩, y⟩ => ?_
    exact hlE' o ((x, y) :)
  refine ⟨φ, hφf, ψ, ?_, ?_⟩
  · rw [← cancel_mono X.ι, Category.assoc, Category.id_comp]
    apply uncurry_injective
    rw [uncurry_natural_left, hψ]
    refine Eq.trans ?_ hφf
    rw [uncurry_natural_left]
    ext d t
    rfl
  · refine curried_hom_ext ?_
    rw [Category.id_comp, Category.assoc, uncurry_natural_left, uncurry_natural_left]
    refine Eq.trans ?_ (show (L ⊗ O) ◁ ψ ≫ U = f from (uncurry_natural_left _ _).symm.trans hψ)
    rw [← hφf, uncurry_natural_left]
    ext d t
    rfl

/-- **The fibre of the marked power is the maps over the slice of the pairing.** -/
theorem exists_fibreCurrying_isIso (z : NFin.{u} _⦋0⦌) :
    ∃ φ : (fullSections q (lift (𝟙 O) (SSet.const z) ≫ β) {x | ∀ e ∈ M,
          IsCoCartesianEdge q (((homVertexEquiv O V).symm x).app (op ⦋1⦌) e)} : SSet.{u}) ⟶
        (fibre (markedPowers.proj q β M) z : SSet.{u}),
      O ◁ (φ ≫ Subfunctor.ι _ ≫ (markedPowers q β M).ι) ≫ powers.eval q β =
          uncurry (Subfunctor.ι _) ∧ IsIso φ := by
  let P : Set (((ihom O).obj V) _⦋0⦌) :=
    {x | ∀ e ∈ M, IsCoCartesianEdge q (((homVertexEquiv O V).symm x).app (op ⦋1⦌) e)}
  let X := fullSections q (lift (𝟙 O) (SSet.const z) ≫ β) P
  let Y := fibre (markedPowers.proj q β M) z
  let E := powers.eval q β
  let U : O ⊗ (X : SSet.{u}) ⟶ V := uncurry X.ι
  obtain ⟨l, hl, hlE⟩ := exists_powers_hom q β (SSet.const z : (X : SSet.{u}) ⟶ NFin.{u}) U (by
    rw [uncurry_fullSections_comp]
    ext d t
    rfl)
  let l' : (X : SSet.{u}) ⟶ (markedPowers q β M : SSet.{u}) :=
    Subcomplex.lift l (range_le_fullSubcomplex l fun y e he => by
      have h := fullSections_vertex y e he
      rw [Equiv.symm_apply_apply] at h
      refine Eq.mp (congrArg (IsCoCartesianEdge q) ?_) h
      refine Eq.trans ?_ (congrArg (fun w => E.app _ (e, w)) (σ_naturality_apply l 0 y))
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hlE _)
        ((e, (X : SSet.{u}).σ 0 y) : (O ⊗ (X : SSet.{u})) _⦋1⦌)).symm
      exact congrArg (fun w => U.app _ (e, w)) (const_app_one y e))
  let φ : (X : SSet.{u}) ⟶ (Y : SSet.{u}) := Subcomplex.lift l' (range_le_fibre _ _ _ hl)
  let f : O ⊗ (Y : SSet.{u}) ⟶ V := O ◁ (Y.ι ≫ (markedPowers q β M).ι) ≫ E
  let ψ : (Y : SSet.{u}) ⟶ (X : SSet.{u}) := Subcomplex.lift (curry f)
    (range_curry_le_fullSections f (by
      simp only [f, E]
      rw [Category.assoc, powers.eval_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
        show (Y.ι ≫ (markedPowers q β M).ι) ≫ powers.proj q β = SSet.const z from
          (Category.assoc _ _ _).trans (fibre_ι_comp _ _)]
      ext d t
      rfl) fun y e he => by
      rw [Equiv.symm_apply_apply]
      refine Eq.mp (congrArg (IsCoCartesianEdge q) ?_)
        ((vertex_mem_fullSubcomplex_iff _).1 y.1.2 e he)
      refine congrArg (fun w => E.app (op ⦋1⦌) (e, w)) ?_
      refine Eq.trans ?_ (congrArg ((Y.ι ≫ (markedPowers q β M).ι).app _) (const_app_one y e)).symm
      exact (σ_naturality_apply (Y.ι ≫ (markedPowers q β M).ι) 0 y).symm)
  have hφl : φ ≫ Y.ι ≫ (markedPowers q β M).ι = l := by
    rw [Subcomplex.lift_ι_assoc, show l' ≫ (markedPowers q β M).ι = l from Subcomplex.lift_ι _ _]
  have hψ : uncurry (ψ ≫ X.ι) = f := by rw [Subcomplex.lift_ι, uncurry_curry]
  have hφU : O ◁ (φ ≫ Y.ι ≫ (markedPowers q β M).ι) ≫ E = U := by rw [hφl]; exact hlE
  refine ⟨φ, hφU, ψ, ?_, ?_⟩
  · rw [← cancel_mono X.ι, Category.assoc, Category.id_comp]
    apply uncurry_injective
    rw [uncurry_natural_left, hψ]
    simp only [f]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc]
    exact hφU
  · refine fibrePowers_hom_ext ?_
    rw [Category.id_comp, Category.assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc, hφU]
    exact (uncurry_natural_left _ _).symm.trans hψ

end FieldTheoryResults.DefectTriple

end
