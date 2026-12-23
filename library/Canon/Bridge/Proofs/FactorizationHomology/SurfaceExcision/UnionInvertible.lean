/-
Symmetric monoidal functors on surfaces invert disjoint unions of embeddings that they invert.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.CoCartesianEdges
import Canon.Bridge.Proofs.InfinityCat.Segal.FibreInvertible
import Canon.Lemmas.FactorizationHomology.SingleHom
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.CollarReparam
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.OperadicNerveUnion

/-!
# Disjoint unions of embeddings that are inverted

A symmetric monoidal functor on surfaces takes the projections of a family to its members and
the morphism of a family to its disjoint union to coCartesian edges.  So if it inverts each of
the embeddings `g i : A i ⟶ B i`, then it inverts the morphism of families that they form, and
then every embedding of the disjoint union of the `A i` in that of the `B i` that restricts to
them.

## Main results

* `InfinityCat.OperadicNerve.IsDisjointUnion.comp_equiv`
* `InfinityCat.OperadicNerve.exists_union`
* `FactorizationHomology.Mfld2Op.isInvertibleEdge_map_diagonal`
* `FactorizationHomology.Mfld2Op.isInvertibleEdge_map_of_isDisjointUnion`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Set InfinityCat

noncomputable section

namespace InfinityCat.OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- A disjoint union is a disjoint union along any reindexing of its members. -/
theorem IsDisjointUnion.comp_equiv {α β : Type} (e : α ≃ β) {N : β → C} {S : C}
    {inc : ∀ b, N b ⟶ S} (hS : IsDisjointUnion U N S inc) :
    IsDisjointUnion U (fun a => N (e a)) S fun a => inc (e a) := by
  obtain ⟨hinj, hdisj, hcover, hemb, hdesc⟩ := hS
  refine ⟨fun a => hinj (e a), fun a a' h => hdisj (e.injective.ne h), ?_, fun Z => ?_,
    fun Z f hf hff => ?_⟩
  · rw [← hcover]
    exact e.surjective.iUnion_comp fun b => range (U.map (inc b))
  · exact (Homeomorph.piCongrLeft (Y := fun b => N b ⟶ Z) e).symm.isEmbedding.comp (hemb Z)
  · obtain ⟨h, hh⟩ := hdesc Z (Equiv.piCongrLeft (fun b => N b ⟶ Z) e f)
      (fun b => by
        obtain ⟨a, rfl⟩ := e.surjective b
        rw [Equiv.piCongrLeft_apply_apply]
        exact hf a)
      (fun b b' hbb' => by
        obtain ⟨a, rfl⟩ := e.surjective b
        obtain ⟨a', rfl⟩ := e.surjective b'
        rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
        exact hff fun ha => hbb' (congrArg e ha))
    exact ⟨h, fun a => (hh (e a)).trans (Equiv.piCongrLeft_apply_apply _ _ _ _)⟩

/-- An object is the disjoint union of the family with one member that it forms. -/
theorem isDisjointUnion_of_unique {ι : Type} [Unique ι] {M : ι → C} {S : C}
    (inc : ∀ i, M i ⟶ S) [IsIso (inc default)] (hC : ∀ X Y Z : C,
      Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) :
    IsDisjointUnion U M S inc := by
  refine ⟨fun i => ?_, fun i j h => absurd (Subsingleton.elim i j) h, ?_, fun Z => ?_,
    fun Z f _ _ => ?_⟩
  · obtain rfl : i = default := Subsingleton.elim _ _
    exact (bijective_map_iso (asIso (inc default))).1
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ⟨default, ?_⟩
    exact (bijective_map_iso (asIso (inc default))).2 x
  · refine Function.LeftInverse.isEmbedding
      (f := fun t : ∀ i, M i ⟶ Z => inv (inc default) ≫ t default) (fun g => by simp) ?_ ?_
    · exact (continuous_precomp hC _ Z).comp (continuous_apply default)
    · exact continuous_pi fun i => continuous_precomp hC (inc i) Z
  · refine ⟨inv (inc default) ≫ f default, fun i => ?_⟩
    obtain rfl : i = default := Subsingleton.elim _ _
    simp

/-- A morphism of families with the strict composite of two morphisms is the long edge of a
triangle on their edges. -/
theorem exists_triangle_comp {X Y Z : Fam U hC} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∃ t : (OperadicNerve U hC) _⦋2⦌, (OperadicNerve U hC).δ 2 t = edge f ∧
      (OperadicNerve U hC).δ 0 t = edge g ∧ (OperadicNerve U hC).δ 1 t = edge (f ≫ g) :=
  ⟨triangle f g (Path.refl _), δ_two_triangle _ _ _, δ_zero_triangle _ _ _,
    δ_one_triangle _ _ _⟩

/-- A family projects to each of its members by a coCartesian edge over the map that keeps that
member. -/
theorem exists_rho (X : Fam U hC) (i : Fin X.1) :
    ∃ r : X ⟶ Fam.singleObj U hC (X.2 i),
      r.1 i = Sum.inr ⟨(0 : Fin 1), 𝟙 (X.2 i)⟩ ∧ (∀ j, j ≠ i → r.1 j = Sum.inl PUnit.unit) ∧
        Fam.Hom.index r = FinPtd.rho.{u + 1} X.1 i ∧ IsCoCartesianEdge (proj U hC) (edge r) := by
  let F : ∀ j, Fam.Component X (Fam.singleObj U hC (X.2 i)) j := fun j =>
    if h : j = i then Sum.inr ⟨0, eqToHom (congrArg X.2 h)⟩ else Sum.inl PUnit.unit
  have hF : Fam.IsHom F := by
    have key : ∀ j k (f : X.2 j ⟶ (Fam.singleObj U hC (X.2 i)).2 k),
        F j = Sum.inr ⟨k, f⟩ → j = i := fun j k f hf => by
      by_contra hj
      simp [F, hj] at hf
    refine ⟨fun j k f hf => ?_, fun j j' k f f' hjj' hf hf' =>
      absurd ((key j k f hf).trans (key j' k f' hf').symm) hjj'⟩
    obtain rfl := key j k f hf
    simp only [F, dif_pos] at hf
    obtain ⟨rfl, hf'⟩ := Sigma.mk.inj (Sum.inr.inj hf)
    obtain rfl := eq_of_heq hf'
    exact (bijective_map_iso (Iso.refl (X.2 j))).1
  have hi : F i = Sum.inr ⟨(0 : Fin 1), 𝟙 (X.2 i)⟩ := dif_pos rfl
  have hj : ∀ j, j ≠ i → F j = Sum.inl PUnit.unit := fun j h => dif_neg h
  refine ⟨⟨F, hF⟩, hi, hj, funext fun j => ?_, ?_⟩
  · change Sum.elim (fun _ => none) (fun p => some p.1) (F j) = _
    by_cases h : j = i
    · subst h
      rw [hi]
      exact (if_pos rfl).symm
    · rw [hj j h]
      exact (if_neg h).symm
  refine isCoCartesianEdge_edge_of_forall_isDisjointUnion _ fun k inc hinc => ?_
  obtain rfl : k = 0 := Subsingleton.elim _ _
  let d : {j : Fin X.1 // Fam.Hom.index (⟨F, hF⟩ : X ⟶ Fam.singleObj U hC (X.2 i)) j = some 0} :=
    ⟨i, Fam.Hom.index_of_eq_inr _ hi⟩
  have hd : ∀ j : {j : Fin X.1 //
      Fam.Hom.index (⟨F, hF⟩ : X ⟶ Fam.singleObj U hC (X.2 i)) j = some 0}, j = d := fun j => by
    refine Subtype.ext ?_
    by_contra h
    have := (hinc j).symm.trans (hj j.1 h)
    simp at this
  let _ : Unique {j : Fin X.1 //
      Fam.Hom.index (⟨F, hF⟩ : X ⟶ Fam.singleObj U hC (X.2 i)) j = some 0} := ⟨⟨d⟩, hd⟩
  have hd' : inc d = 𝟙 (X.2 i) :=
    eq_of_heq (Sigma.mk.inj (Sum.inr.inj ((hinc d).symm.trans hi))).2
  have : IsIso (inc default) := by
    change IsIso (inc d)
    rw [hd']
    exact IsIso.id _
  exact isDisjointUnion_of_unique inc hC

/-- The morphism of a family to its disjoint union is a coCartesian edge. -/
theorem exists_union {n : ℕ} {N : Fin n → C} {W : C} {inc : ∀ i, N i ⟶ W}
    (hN : IsDisjointUnion U N W inc) :
    ∃ c : (show Fam U hC from ⟨n, N⟩) ⟶ Fam.singleObj U hC W,
      (∀ i, c.1 i = Sum.inr ⟨(0 : Fin 1), inc i⟩) ∧ IsCoCartesianEdge (proj U hC) (edge c) := by
  refine ⟨⟨fun i => Sum.inr ⟨(0 : Fin 1), inc i⟩, fun i j f hf => ?_,
    fun i i' j f f' hii' hf hf' => ?_⟩, fun i => rfl,
    isCoCartesianEdge_edge_of_forall_isDisjointUnion _ fun j c hc => ?_⟩
  · obtain ⟨rfl, hf'⟩ := Sigma.mk.inj (Sum.inr.inj hf)
    obtain rfl := eq_of_heq hf'
    exact hN.1 i
  · obtain ⟨rfl, h1⟩ := Sigma.mk.inj (Sum.inr.inj hf)
    obtain rfl := eq_of_heq h1
    obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hf')).2
    exact hN.2.1 hii'
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    have hc' := fun i => (eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hc i))).2).symm
    obtain rfl : c = _ := funext hc'
    exact IsDisjointUnion.comp_equiv (Equiv.subtypeUnivEquiv fun i => rfl) hN

end InfinityCat.OperadicNerve

namespace FactorizationHomology

namespace Mfld2Op

open InfinityCat.OperadicNerve

variable {s : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
  {G : (Mfld2Op.{u} s).1 ⟶ V} {n : ℕ} {A B : Fin n → Surface.{u} s}

/-- The map of index sets of a morphism of families is the image of its edge. -/
theorem app_map_edge (hG : G ≫ q = (Mfld2Op.{u} s).2)
    {X Y : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)} (f : X ⟶ Y) :
    q.app _ (G.app _ (OperadicNerve.edge f)) =
      ComposableArrows.mk₁ ((OperadicNerve.Fam.indexFunctor _ _).map f) :=
  (congrArg (fun φ : (Mfld2Op.{u} s).1 ⟶ NFin.{u + 1} => φ.app _ (OperadicNerve.edge f)) hG).trans
    (OperadicNerve.proj_app_edge f)

/-- A symmetric monoidal functor on surfaces that inverts embeddings `g i : A i ⟶ B i` inverts
the morphism of families that they form. -/
theorem isInvertibleEdge_map_diagonal [hq : IsSymmetricMonoidal q]
    (hG : IsSymMonFunctor (Mfld2Op.{u} s).2 q G) (g : ∀ i, A i ⟶ B i)
    (hg : ∀ i, IsInvertibleEdge (Edge.mk' (G.app _ (OperadicNerve.edge (singleHom (g i)))))) :
    IsInvertibleEdge (Edge.mk' (G.app _ (OperadicNerve.edge
      (X := (⟨n, A⟩ : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)))
      (Y := (⟨n, B⟩ : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)))
      ⟨fun i => Sum.inr ⟨i, g i⟩,
        OperadicNerve.Fam.isHom_diagonal g fun i => Surface.injective_forget_map _⟩))) := by
  have hin := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hinv : ∀ e : V _⦋1⦌, IsInvertibleEdge (Edge.mk' e) → IsCoCartesianEdge q e := fun e he =>
    isCoCartesianEdge_of_isEquivalenceEdge hin ((isInvertibleEdge_iff_isEquivalenceEdge _).1 he)
  have htri : ∀ {X Y Z : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)}
      (f : X ⟶ Y) (k : Y ⟶ Z), ∃ t : V _⦋2⦌,
        V.δ 2 t = G.app _ (OperadicNerve.edge f) ∧ V.δ 0 t = G.app _ (OperadicNerve.edge k) ∧
          V.δ 1 t = G.app _ (OperadicNerve.edge (f ≫ k)) := fun f k => by
    obtain ⟨t, h₂, h₀, h₁⟩ := exists_triangle_comp f k
    exact ⟨G.app _ t, (δ_naturality_apply G 2 t).symm.trans (congrArg _ h₂),
      (δ_naturality_apply G 0 t).symm.trans (congrArg _ h₀),
      (δ_naturality_apply G 1 t).symm.trans (congrArg _ h₁)⟩
  let XA : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) := ⟨n, A⟩
  let XB : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) := ⟨n, B⟩
  let E : XA ⟶ XB := ⟨fun i => Sum.inr ⟨i, g i⟩,
    OperadicNerve.Fam.isHom_diagonal g fun i => Surface.injective_forget_map _⟩
  have hEmem : G.app _ (OperadicNerve.edge E) ∈ (fibre q (NFin.pt n)).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff (NFin.pt.{u + 1} n) _).2 ⟨SimplexCategory.σ 0,
      ((app_map_edge hG.1 E).trans (nerve.σ_zero_nerveEquiv_symm (FinPtd.of.{u + 1} n)).symm).symm⟩
  refine isInvertibleEdge_of_edge_eq
    (f := (Edge.mk' (⟨_, hEmem⟩ : (fibre q (NFin.pt.{u + 1} n) : SSet.{u + 1}) _⦋1⦌)).map
      (fibre q (NFin.pt n)).ι) rfl
    ((isInvertibleEdge_of_forall_rho _ fun i => ?_).map _)
  obtain ⟨rA, hrA, hrA', -, hrAc⟩ := exists_rho XA i
  obtain ⟨rB, hrB, hrB', hrBi, hrBc⟩ := exists_rho XB i
  obtain ⟨t, h₂, h₀, h₁⟩ := htri E rB
  obtain ⟨t', h₂', h₀', h₁'⟩ := htri rA (singleHom (g i))
  refine ⟨t, h₂, h₀.symm ▸ hG.2 _ hrBc, ?_, ?_⟩
  · rw [h₀, app_map_edge hG.1]
    exact congrArg ComposableArrows.mk₁ hrBi
  · have heq : E ≫ rB = rA ≫ singleHom (g i) := by
      refine Subtype.ext (funext fun j => ?_)
      change OperadicNerve.Fam.compComponent (X := XA) (Y := XB) (i := j) (Sum.inr ⟨j, g j⟩)
          rB.1 =
        OperadicNerve.Fam.compComponent (rA.1 j) (singleHom (g i)).1
      by_cases hji : j = i
      · subst hji
        rw [hrA]
        dsimp only [OperadicNerve.Fam.compComponent, Sum.elim_inr]
        rw [hrB]
        exact congrArg Sum.inr (congrArg (Sigma.mk (β := fun _ : Fin 1 => A j ⟶ B j) 0)
          ((Category.comp_id (g j)).trans (Category.id_comp (g j)).symm))
      · rw [hrA' j hji]
        dsimp only [OperadicNerve.Fam.compComponent, Sum.elim_inr]
        rw [hrB' j hji]
        rfl
    rw [h₁, heq, ← h₁']
    exact IsCoCartesianEdge.comp_triangle hin t' (h₂'.symm ▸ hG.2 _ hrAc)
      (h₀'.symm ▸ hinv _ (hg i))

/-- A symmetric monoidal functor on surfaces that inverts embeddings `g i : A i ⟶ B i` inverts
every embedding of a disjoint union of the `A i` in one of the `B i` that restricts to them. -/
theorem isInvertibleEdge_map_of_isDisjointUnion [hq : IsSymmetricMonoidal q]
    (hG : IsSymMonFunctor (Mfld2Op.{u} s).2 q G) {S T : Surface.{u} s} {incA : ∀ i, A i ⟶ S}
    {incB : ∀ i, B i ⟶ T} (hA : IsDisjointUnion (Surface.forget.{u} s) A S incA)
    (hB : IsDisjointUnion (Surface.forget.{u} s) B T incB) (g : ∀ i, A i ⟶ B i) (h : S ⟶ T)
    (hgh : ∀ i, incA i ≫ h = g i ≫ incB i)
    (hg : ∀ i, IsInvertibleEdge (Edge.mk' (G.app _ (OperadicNerve.edge (singleHom (g i)))))) :
    IsInvertibleEdge (Edge.mk' (G.app _ (OperadicNerve.edge (singleHom h)))) := by
  have hin := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hinv : ∀ e : V _⦋1⦌, IsInvertibleEdge (Edge.mk' e) → IsCoCartesianEdge q e := fun e he =>
    isCoCartesianEdge_of_isEquivalenceEdge hin ((isInvertibleEdge_iff_isEquivalenceEdge _).1 he)
  have htri : ∀ {X Y Z : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)}
      (f : X ⟶ Y) (k : Y ⟶ Z), ∃ t : V _⦋2⦌,
        V.δ 2 t = G.app _ (OperadicNerve.edge f) ∧ V.δ 0 t = G.app _ (OperadicNerve.edge k) ∧
          V.δ 1 t = G.app _ (OperadicNerve.edge (f ≫ k)) := fun f k => by
    obtain ⟨t, h₂, h₀, h₁⟩ := exists_triangle_comp f k
    exact ⟨G.app _ t, (δ_naturality_apply G 2 t).symm.trans (congrArg _ h₂),
      (δ_naturality_apply G 0 t).symm.trans (congrArg _ h₀),
      (δ_naturality_apply G 1 t).symm.trans (congrArg _ h₁)⟩
  let XA : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) := ⟨n, A⟩
  let XB : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) := ⟨n, B⟩
  let E : XA ⟶ XB := ⟨fun i => Sum.inr ⟨i, g i⟩,
    OperadicNerve.Fam.isHom_diagonal g fun i => Surface.injective_forget_map _⟩
  have hE : IsInvertibleEdge (Edge.mk' (G.app _ (OperadicNerve.edge E))) :=
    isInvertibleEdge_map_diagonal hG g hg
  obtain ⟨cA, hcA, hcAc⟩ := exists_union hA
  obtain ⟨cB, hcB, hcBc⟩ := exists_union hB
  obtain ⟨t, h₂, h₀, h₁⟩ := htri E cB
  obtain ⟨t', h₂', h₀', h₁'⟩ := htri cA (singleHom h)
  have heq : E ≫ cB = cA ≫ singleHom h := by
    refine Subtype.ext (funext fun i => ?_)
    change OperadicNerve.Fam.compComponent (X := XA) (Y := XB) (i := i) (Sum.inr ⟨i, g i⟩)
        cB.1 = OperadicNerve.Fam.compComponent (cA.1 i) (singleHom h).1
    dsimp only [OperadicNerve.Fam.compComponent, Sum.elim_inr]
    rw [hcA, hcB]
    exact congrArg Sum.inr (congrArg (Sigma.mk (0 : Fin 1)) (hgh i).symm)
  have hlong : IsCoCartesianEdge q (V.δ 1 t') := by
    rw [h₁', ← heq, ← h₁]
    exact IsCoCartesianEdge.comp_triangle hin t (h₂.symm ▸ hinv _ hE) (h₀.symm ▸ hG.2 _ hcBc)
  have hcoc := IsCoCartesianEdge.of_triangle hin t' (h₂'.symm ▸ hG.2 _ hcAc) hlong
  rw [h₀'] at hcoc
  rw [isInvertibleEdge_iff_isEquivalenceEdge]
  refine hcoc.isEquivalenceEdge_of_degenerate hin (s := NFin.pt.{u + 1} 1) ?_
  refine (app_map_edge hG.1 (singleHom h)).trans
    (Eq.trans ?_ (nerve.σ_zero_nerveEquiv_symm (FinPtd.of.{u + 1} 1)).symm)
  exact congrArg ComposableArrows.mk₁ (funext fun i => congrArg some (Subsingleton.elim _ _))

end Mfld2Op

end FactorizationHomology
