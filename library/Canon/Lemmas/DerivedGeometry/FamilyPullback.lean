import Canon.Lemmas.DerivedGeometry.FamilyFunctorEdges
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Pullback and the functors of a family

A family of modules over pairs of a chain and dg points sees pullback: over an object `c'`, the
objects of `T` with a map of `c'` to their object form a category, and the family sends its
chains to simplices of quasi-coherent sheaves on the value at `c'`, namely the functors followed
by pullback on chains over one object.  So a coCartesian map over `f : c' ⟶ c` gives an
isomorphism from the pullback of the value of its source to that of its target, which commutes
with the maps over `c` and `c'` that commute with it.

## Main results

* `DerivedGeometry.IsFamilyOver.exists_chainsFunctor`: the simplices.
* `DerivedGeometry.IsFamilyOver.exists_pullbackIso`: the isomorphism.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry

open Prestack

variable {k : Type u} [CommRing k] {C : Type (u + 1)} [Category.{u} C]
  {T : Type (u + 1)} [Category.{u} T] (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}) (G : C ⥤ Prestack k)

/-- The objects of `T` with a map of `c` to their object. -/
abbrev ObjectsUnder (c : C) : Type (u + 1) :=
  CostructuredArrow (pr ⋙ CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1}) (op c)

variable {pr} in
/-- The chain in `T` of a chain of objects under `c`. -/
abbrev underChain {c : C} {d : ℕ} (σ : ComposableArrows (ObjectsUnder pr c) d) :
    ComposableArrows T d :=
  σ ⋙ CostructuredArrow.proj _ _

variable {pr} in
/-- The chains in `T` of the chains of objects under `c`. -/
abbrev underMap (c : C) : nerve (ObjectsUnder pr c) ⟶ (nerve T : SSet.{u + 1}) :=
  nerveMap (CostructuredArrow.proj _ _)

/-- The pair of a chain of objects under `c` and a simplex of dg points of the value at `c`: the
chain with the points carried to its last object. -/
def pairsUnder (c : C) :
    (dgPoints (G.obj c) : SSet.{u + 1}) ⊗ nerve (ObjectsUnder pr c) ⟶
      (familyPairs pr G : SSet.{u + 1}) where
  app d := ↾fun w => ⟨(underChain w.2,
    ⟨underChain w.2 ⋙ pr ⋙ CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1},
      ((G ⋙ dgPointsFunctor k).map
        ((w.2 : ComposableArrows (ObjectsUnder pr c) _).obj (Fin.last _)).hom.unop).app d w.1⟩),
    rfl⟩
  naturality {d d'} θ := by
    ext ⟨z, σ⟩
    refine Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq ?_)))
    exact (map_app_map_app (G ⋙ dgPointsFunctor k) _ _ _
      ((congrArg Quiver.Hom.unop (CostructuredArrow.w
        ((σ : ComposableArrows (ObjectsUnder pr c) _).map (homOfLE (Fin.le_last _))))).trans
        rfl) θ z).trans (by rfl) |>.symm

variable [Algebra ℚ k] {pr G}
  {Φ : (familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k}
  {Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ QCohTensor (G.obj c)}

omit [Algebra ℚ k] in
/-- A chain over one object, as a simplex of the fibre, and the same chain under `c'`, give the
same pairs. -/
theorem pairsUnder_eq {c c' : C} (q : c' ⟶ c) {d : SimplexCategoryᵒᵖ}
    (z : (dgPoints (G.obj c') : SSet.{u + 1}).obj d)
    (σ : (nerve (ObjectsUnder pr c')).obj d) (x : (operatorFibre pr c : SSet.{u + 1}).obj d)
    (hσ : underChain σ = x.1)
    (hq : (σ.obj (Fin.last _)).hom ≍ q.op) :
    (pairsUnder pr G c').app d (z, σ) =
      (pairsOver pr G c).app d ((dgPointsMap (G.map q)).app d z, x) := by
  obtain ⟨φ, hφ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 x.2
  have hb : underChain σ ⋙ pr ⋙ CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1} =
      (CategoryTheory.Functor.const _).obj (op c) := by
    rw [hσ]
    exact hφ.symm.trans rfl
  refine Subtype.ext (Prod.ext hσ (Sigma.ext hb ?_))
  have key : ∀ (b : Cᵒᵖ) (r : b ⟶ op c'), b = op c → r ≍ q.op →
      ((G ⋙ dgPointsFunctor k).map r.unop).app d z ≍ (dgPointsMap (G.map q)).app d z := by
    rintro b r rfl h
    obtain rfl := eq_of_heq h
    rfl
  exact key _ _ (CategoryTheory.Functor.congr_obj hb (Fin.last _)) hq

/-- **The family on chains of objects under `c'`.**  Its values are quasi-coherent sheaves on
the value at `c'`; on a chain over one object it is the functor of that object followed by
pullback; it sends the coCartesian maps to coCartesian edges. -/
theorem IsFamilyOver.exists_chainsFunctor (h : IsFamilyOver pr G Φ Λ) (c' : C) :
    ∃ N : nerve (ObjectsUnder pr c') ⟶ QCohTensor (G.obj c'),
      N ≫ qcohProj (G.obj c') = underMap (pr := pr) c' ≫ operatorToNFin pr ∧
      (∀ (c : C) (q : c' ⟶ c) (n : ℕ) (σ : (nerve (ObjectsUnder pr c')) _⦋n⦌)
        (x : (operatorFibre pr c : SSet.{u + 1}) _⦋n⦌), underChain σ = x.1 →
        (∀ j, (σ.obj j).hom ≍ q.op) →
        N.app _ σ = (pullback (G.map q)).app _ ((Λ c).app _ x)) ∧
      ∀ σ : (nerve (ObjectsUnder pr c')) _⦋1⦌,
        pr.IsStronglyCocartesian (pr.map (underChain σ).hom) (underChain σ).hom →
        IsCoCartesianEdge (qcohProj (G.obj c')) (N.app _ σ) := by
  let g := dgPoints.algebra (G.obj c') ▷ NFin.{u + 1}
  let l := pairsUnder pr G c' ≫ Φ
  have hl : l ≫ moduleFamilyProj k = (dgPoints (G.obj c') : SSet.{u + 1}) ◁
      (underMap c' ≫ operatorToNFin pr) ≫ g := by
    change (pairsUnder pr G c' ≫ Φ) ≫ _ = _
    rw [Category.assoc, h.comp_proj]
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨z, σ⟩ => ?_)
    refine Prod.ext ?_ rfl
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (dgPointsMap_algebra (G.map
        ((σ : ComposableArrows (ObjectsUnder pr c') _).obj (Fin.last _)).hom.unop)) d) z :)
  -- a chain over one object: the functor of the object, pulled back
  have hval : ∀ (c : C) (q : c' ⟶ c) (d : SimplexCategoryᵒᵖ)
      (z : (dgPoints (G.obj c') : SSet.{u + 1}).obj d) (σ : (nerve (ObjectsUnder pr c')).obj d)
      (x : (operatorFibre pr c : SSet.{u + 1}).obj d), underChain σ = x.1 →
      (σ.obj (Fin.last _)).hom ≍ q.op →
      l.app d (z, σ) = (familiesMap (moduleFamilyProj k)
        (dgPoints.algebra (G.obj c) ▷ NFin.{u + 1})).app d
          ((dgPointsMap (G.map q)).app d z, (Λ c).app d x) := fun c q d z σ x hσ hq => by
    refine (congrArg (Φ.app d) (pairsUnder_eq q z σ x hσ hq)).trans ?_
    have hr : (dgPoints (G.obj c) : SSet.{u + 1}) ◁ Λ c ≫ familiesMap (moduleFamilyProj k)
        (dgPoints.algebra (G.obj c) ▷ NFin.{u + 1}) = pairsOver pr G c ≫ Φ :=
      (uncurry_eq_familiesMap (q := moduleFamilyProj k)
        (g := dgPoints.algebra (G.obj c) ▷ NFin.{u + 1}) (Λ c)).symm.trans (h.restrict c)
    exact (congrArg (fun t : (dgPoints (G.obj c) : SSet.{u + 1}) ⊗
      (operatorFibre pr c : SSet.{u + 1}) ⟶ moduleFamily k =>
        t.app d ((dgPointsMap (G.map q)).app d z, x)) hr).symm
  obtain ⟨N, hN₁, hN₂⟩ := exists_hom_coCartesianSections (q := moduleFamilyProj k) (g := g) l
    (underMap c' ≫ operatorToNFin pr) hl fun e y => by
      let A : ObjectsUnder pr c' := (y : ComposableArrows (ObjectsUnder pr c') 0).obj 0
      let x₀ : (operatorFibre pr (pr.obj A.left).1.unop : SSet.{u + 1}) _⦋0⦌ :=
        ⟨ComposableArrows.mk₀ A.left, (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
          ⟨𝟙 _, (ComposableArrows.ext₀ rfl :
            ((nerveEquiv.symm (op (pr.obj A.left).1.unop) : ComposableArrows Cᵒᵖ 0)) =
              ComposableArrows.mk₀ A.left ⋙ pr ⋙ CategoryTheory.Prod.fst _ _)⟩⟩
      let x : (operatorFibre pr (pr.obj A.left).1.unop : SSet.{u + 1}) _⦋1⦌ :=
        (operatorFibre pr _ : SSet.{u + 1}).σ 0 x₀
      rw [hval _ A.hom.unop _ e _ x (by
        change underChain ((nerve (ObjectsUnder pr c')).σ 0 y) = (nerve T).σ 0 _
        exact (σ_naturality_apply (underMap c') 0 y).trans
          (congrArg ((nerve T).σ 0) (ComposableArrows.ext₀ rfl))) HEq.rfl]
      have := isCoCartesianEdge_familiesMap (q := moduleFamilyProj k)
        (g := dgPoints.algebra (G.obj (pr.obj A.left).1.unop) ▷ NFin.{u + 1})
        ((dgPointsMap (G.map A.hom.unop)).app _ e)
        ((Λ _).app _ x₀)
      exact (congrArg (fun w => IsCoCartesianEdge (moduleFamilyProj k)
        ((familiesMap (moduleFamilyProj k) _).app _
          ((dgPointsMap (G.map A.hom.unop)).app _ e, w))) (σ_naturality_apply (Λ _) 0 x₀)).mpr this
  refine ⟨N, hN₂, fun c q n σ x hσ hq => ?_, fun σ hc => ?_⟩
  · refine yonedaEquiv.symm.injective (coCartesianSections_hom_ext ?_ ?_)
    · change MonoidalClosed.uncurry (yonedaEquiv.symm (N.app _ σ) ≫ _) =
        MonoidalClosed.uncurry (yonedaEquiv.symm ((pullback (G.map q)).app _ ((Λ c).app _ x)) ≫ _)
      rw [← yonedaEquiv_symm_comp, ← yonedaEquiv_symm_comp, ← yonedaEquiv_symm_comp,
        Category.assoc, MonoidalClosed.uncurry_natural_left, hN₁]
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨z, s⟩ => ?_)
      refine (hval c q d z _ ((yonedaEquiv.symm x).app d s) ?_ ?_).trans ?_
      · exact (congrArg (fun w => (nerve T).map (stdSimplex.objEquiv s).op w) hσ)
      · exact hq _
      · rfl
    · refine yonedaEquiv.injective ?_
      refine ((ConcreteCategory.congr_hom (NatTrans.congr_app hN₂ _) σ).trans ?_).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback_proj (G.map q)) _) _).symm
      refine (congrArg ((operatorToNFin pr).app _) hσ).trans ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (h.proj c) _) x).symm
  · have := quasicategory_dgAlgebra k
    have := quasicategory_tensor_NFin (DGAlgebra k)
    refine ((isCoCartesianFamily_moduleFamilyProj k).1.isCoCartesianEdge_familiesProj_iff
      (g := g) _).2 fun z => ?_
    refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mpr
      (h.isCoCartesianEdge
        ((pairsUnder pr G c').app _ ((dgPoints (G.obj c') : SSet.{u + 1}).σ 0 z, σ)) hc
        ⟨(dgPoints.algebra (G.obj c')).app _ z, ?_⟩)
    · exact congrArg (fun t : (dgPoints (G.obj c') : SSet.{u + 1}) ⊗
        nerve (ObjectsUnder pr c') ⟶ moduleFamily k =>
          t.app _ ((dgPoints (G.obj c') : SSet.{u + 1}).σ 0 z, σ))
        ((uncurry_eq_familiesMap (q := moduleFamilyProj k) (g := g) N).symm.trans hN₁)
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra (G.map
        ((σ : ComposableArrows (ObjectsUnder pr c') 1).obj (Fin.last _)).hom.unop)) _) _).trans
        (σ_naturality_apply (dgPoints.algebra (G.obj c')) 0 z)

/-- A map over the identity of the position. -/
theorem operatorToNFin_mk₁ {A B : T} (a : A ⟶ B) (hA : (pr.obj A).2 = FinPtd.of 1)
    (hB : (pr.obj B).2 = FinPtd.of 1) (ha : (pr.map a).2 = eqToHom (hA.trans hB.symm)) :
    (operatorToNFin pr).app (op ⦋1⦌) (ComposableArrows.mk₁ a) =
      NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1) :=
  ComposableArrows.ext₁ hA hB (by
    refine ha.trans ?_
    exact ((eqToHom_trans hA hB.symm).symm.trans
      (congrArg (eqToHom hA ≫ ·) (Category.id_comp (eqToHom hB.symm)).symm)))

/-- The image of a square of edges commutes in the homotopy category. -/
theorem comm_of_compStruct {X Y : SSet.{u}} (F : X ⟶ Y) {a b : X _⦋0⦌}
    {ea : Edge a a} {eu : Edge a b} {eb : Edge b b} {ec : Edge a b}
    (s₁ : Edge.CompStruct ea eu ec) (s₂ : Edge.CompStruct eu eb ec) {x y : Y _⦋0⦌}
    (hx : F.app _ a = x) (hy : F.app _ b = y) {α : Edge x x} {μ : Edge x y} {β : Edge y y}
    (hα : α.edge = F.app _ ea.edge) (hμ : μ.edge = F.app _ eu.edge)
    (hβ : β.edge = F.app _ eb.edge) :
    HomotopyCategory.homMk α.toTruncated ≫ HomotopyCategory.homMk μ.toTruncated =
      HomotopyCategory.homMk μ.toTruncated ≫ HomotopyCategory.homMk β.toTruncated := by
  subst hx hy
  obtain rfl : α = ea.map F := Edge.ext hα
  obtain rfl : μ = eu.map F := Edge.ext hμ
  obtain rfl : β = eb.map F := Edge.ext hβ
  exact (HomotopyCategory.homMk_comp_homMk (s₁.map F).toTruncated).trans
    (HomotopyCategory.homMk_comp_homMk (s₂.map F).toTruncated).symm

/-- **A coCartesian map over `f` is an isomorphism from the pullback, natural in the maps over
its ends.** -/
theorem IsFamilyOver.exists_pullbackIso (h : IsFamilyOver pr G Φ Λ) {c c' : C} (f : c' ⟶ c)
    {A B : T} (hA : pr.obj A = (op c, FinPtd.of 1)) (hB : pr.obj B = (op c', FinPtd.of 1))
    (u : A ⟶ B) (hu : pr.map u = eqToHom hA ≫ ((f.op, 𝟙 _) : (op c, _) ⟶ (op c', _)) ≫
      eqToHom hB.symm)
    (hc : pr.IsStronglyCocartesian (pr.map u) u)
    (a₀ : (operatorFibre pr c : SSet.{u + 1}) _⦋0⦌) (ha₀ : a₀.1 = ComposableArrows.mk₀ A)
    (b₀ : (operatorFibre pr c' : SSet.{u + 1}) _⦋0⦌) (hb₀ : b₀.1 = ComposableArrows.mk₀ B)
    {M : (QCoh (G.obj c) : SSet.{u + 1}) _⦋0⦌} (hM : M.1 = (Λ c).app _ a₀)
    {N : (QCoh (G.obj c') : SSet.{u + 1}) _⦋0⦌} (hN : N.1 = (Λ c').app _ b₀) :
    ∃ θ : (qcohHo.map (G.map f).op).toFunctor.obj (SSet.hoObj M) ⟶ SSet.hoObj N,
      IsIso θ ∧ ∀ (a : A ⟶ A) (b : B ⟶ B), u ≫ b = a ≫ u →
        ∀ (xa : (operatorFibre pr c : SSet.{u + 1}) _⦋1⦌)
          (xb : (operatorFibre pr c' : SSet.{u + 1}) _⦋1⦌),
          xa.1 = ComposableArrows.mk₁ a → xb.1 = ComposableArrows.mk₁ b →
        ∀ (eM : Edge M M) (eN : Edge N N),
          eM.edge.1 = (Λ c).app _ xa → eN.edge.1 = (Λ c').app _ xb →
          (qcohHo.map (G.map f).op).toFunctor.map (HomotopyCategory.homMk eM.toTruncated) ≫ θ =
            θ ≫ HomotopyCategory.homMk eN.toTruncated := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  obtain ⟨Ψ, hΨ₁, hΨ₂, hΨ₃⟩ := h.exists_chainsFunctor c'
  have : InnerFibration (qcohProj (G.obj c')) :=
    (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) _).1.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (QCoh (G.obj c') : SSet.{u + 1}) := inferInstance
  let S : (nerve (ObjectsUnder pr c')).Subcomplex :=
    fibre (Ψ ≫ qcohProj (G.obj c')) (NFin.pt.{u + 1} 1)
  let Ψ₁ : (S : SSet.{u + 1}) ⟶ QCoh (G.obj c') :=
    Subcomplex.lift (S.ι ≫ Ψ) (InfinityCat.range_le_fibre _ _ _ (by
      rw [Category.assoc]
      exact InfinityCat.fibre_ι_comp _ _))
  have h1 : (pr.obj A).1 = op c := congrArg Prod.fst hA
  have h2 : (pr.obj B).1 = op c' := congrArg Prod.fst hB
  let A' : ObjectsUnder pr c' := CostructuredArrow.mk (Y := A) (eqToHom h1 ≫ f.op)
  let B' : ObjectsUnder pr c' := CostructuredArrow.mk (Y := B) (eqToHom h2)
  have hA' : (eqToHom h1 ≫ f.op) ≍ f.op := eqToHom_comp_heq _ _
  have hB' : (eqToHom h2) ≍ (𝟙 c').op := eqToHom_heq_id_cod _ _ h2
  have hpt : ∀ {X Y : ObjectsUnder pr c'} (φ : X ⟶ Y) (hX : (pr.obj X.left).2 = FinPtd.of 1)
      (hY : (pr.obj Y.left).2 = FinPtd.of 1),
      (pr.map φ.left).2 = eqToHom (hX.trans hY.symm) →
        (ComposableArrows.mk₁ φ : ComposableArrows (ObjectsUnder pr c') 1) ∈ S.obj (op ⦋1⦌) :=
    fun φ hX hY hφ => (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, by
      refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app hΨ₁ _) _).trans
        ((congrArg ((operatorToNFin pr).app _) (ComposableArrows.ext₁ rfl rfl
          ((Category.id_comp _).trans (Category.comp_id _)).symm :
          ((underMap c').app (op ⦋1⦌) (ComposableArrows.mk₁ φ :
            ComposableArrows (ObjectsUnder pr c') 1) : ComposableArrows T 1) =
            ComposableArrows.mk₁ φ.left)).trans
          (operatorToNFin_mk₁ φ.left hX hY hφ))).symm
      rfl⟩
  have a1 : (pr.obj A).2 = FinPtd.of 1 := congrArg Prod.snd hA
  have b1 : (pr.obj B).2 = FinPtd.of 1 := congrArg Prod.snd hB
  have hu₁ : (pr.map u).1 = eqToHom h1 ≫ f.op ≫ eqToHom h2.symm := by
    rw [hu]
    simp [eqToHom_fst]
  have hu₂ : (pr.map u).2 = eqToHom (a1.trans b1.symm) := by
    rw [hu]
    simp [eqToHom_snd]
  let u' : A' ⟶ B' := CostructuredArrow.homMk u (by simp [A', B', hu₁])
  let va : (S : SSet.{u + 1}) _⦋0⦌ := ⟨ComposableArrows.mk₀ A',
    (congrArg (· ∈ S.obj (op ⦋0⦌)) (ComposableArrows.ext₀ rfl :
      (nerve (ObjectsUnder pr c')).map (SimplexCategory.δ 1).op (ComposableArrows.mk₁ u') =
        ComposableArrows.mk₀ A')).mp (S.map (SimplexCategory.δ 1).op (hpt u' a1 b1 hu₂))⟩
  let vb : (S : SSet.{u + 1}) _⦋0⦌ := ⟨ComposableArrows.mk₀ B',
    (congrArg (· ∈ S.obj (op ⦋0⦌)) (ComposableArrows.ext₀ rfl :
      (nerve (ObjectsUnder pr c')).map (SimplexCategory.δ 0).op (ComposableArrows.mk₁ u') =
        ComposableArrows.mk₀ B')).mp (S.map (SimplexCategory.δ 0).op (hpt u' a1 b1 hu₂))⟩
  let eu : Edge va vb := Edge.mk ⟨ComposableArrows.mk₁ u', hpt u' a1 b1 hu₂⟩
    (Subtype.ext (ComposableArrows.ext₀ rfl)) (Subtype.ext (ComposableArrows.ext₀ rfl))
  have hva : Ψ₁.app _ va = (underlyingPullback (G.map f)).app _ M := Subtype.ext
    ((hΨ₂ c f 0 _ a₀ ((ComposableArrows.ext₀ rfl : underChain (ComposableArrows.mk₀ A') =
      ComposableArrows.mk₀ A).trans ha₀.symm) fun j => by
      fin_cases j; exact hA').trans (congrArg ((pullback (G.map f)).app _) hM.symm))
  have hid : ∀ {n : ℕ} (z : (QCohTensor (G.obj c') : SSet.{u + 1}) _⦋n⦌),
      (pullback (G.map (𝟙 c'))).app _ z = z := fun z => by
    rw [G.map_id, pullback_id]
    rfl
  have hvb : Ψ₁.app _ vb = N := Subtype.ext
    ((hΨ₂ c' (𝟙 c') 0 _ b₀ ((ComposableArrows.ext₀ rfl : underChain (ComposableArrows.mk₀ B') =
      ComposableArrows.mk₀ B).trans hb₀.symm) fun j => by
      fin_cases j; exact hB').trans ((hid _).trans hN.symm))
  let θe : Edge ((underlyingPullback (G.map f)).app _ M) N := (eu.map Ψ₁).ofEq hva hvb
  refine ⟨HomotopyCategory.homMk θe.toTruncated, ?_, fun a b hab xa xb hxa hxb eM eN heM heN => ?_⟩
  · obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre (p := qcohProj (G.obj c')) θe
      (hΨ₃ _ (by
        change pr.IsStronglyCocartesian (pr.map ((ComposableArrows.mk₁ u').map' 0 1).left)
          ((ComposableArrows.mk₁ u').map' 0 1).left
        exact hc))
    exact SSet.isIso_homMk_of_invStruct I
  · have ha₂ : (pr.map a).2 = eqToHom rfl ∧ (pr.map a).1 = 𝟙 _ := by
      obtain ⟨φ, hφ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 xa.2
      obtain ⟨φ', hφ'⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 eM.edge.2
      have e' : (qcohProj (G.obj c)).app _ eM.edge.1 = (operatorToNFin pr).app _ xa.1 :=
        (congrArg _ heM).trans (ConcreteCategory.congr_hom (NatTrans.congr_app (h.proj c) _) xa)
      rw [hxa] at hφ e'
      refine ⟨?_, ?_⟩
      · have := congr_arg_heq (fun w : ComposableArrows FinPtd.{u + 1} 1 => w.map' 0 1)
          (hφ'.trans e')
        exact eq_of_heq (this.symm.trans (by rw [a1]; rfl))
      · have := congr_arg_heq (fun w : ComposableArrows Cᵒᵖ 1 => w.map' 0 1) hφ
        exact eq_of_heq (this.symm.trans (by rw [h1]; rfl))
    have hb₂ : (pr.map b).2 = eqToHom rfl ∧ (pr.map b).1 = 𝟙 _ := by
      obtain ⟨φ, hφ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 xb.2
      obtain ⟨φ', hφ'⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 eN.edge.2
      have e' : (qcohProj (G.obj c')).app _ eN.edge.1 = (operatorToNFin pr).app _ xb.1 :=
        (congrArg _ heN).trans (ConcreteCategory.congr_hom (NatTrans.congr_app (h.proj c') _) xb)
      rw [hxb] at hφ e'
      refine ⟨?_, ?_⟩
      · have := congr_arg_heq (fun w : ComposableArrows FinPtd.{u + 1} 1 => w.map' 0 1)
          (hφ'.trans e')
        exact eq_of_heq (this.symm.trans (by rw [b1]; rfl))
      · have := congr_arg_heq (fun w : ComposableArrows Cᵒᵖ 1 => w.map' 0 1) hφ
        exact eq_of_heq (this.symm.trans (by rw [h2]; rfl))
    let a' : A' ⟶ A' := CostructuredArrow.homMk a (by simp [A', ha₂.2])
    let b' : B' ⟶ B' := CostructuredArrow.homMk b (by simp [B', hb₂.2])
    let ea : Edge va va := Edge.mk ⟨ComposableArrows.mk₁ a', hpt a' a1 a1 ha₂.1⟩
      (Subtype.ext (ComposableArrows.ext₀ rfl)) (Subtype.ext (ComposableArrows.ext₀ rfl))
    let eb : Edge vb vb := Edge.mk ⟨ComposableArrows.mk₁ b', hpt b' b1 b1 hb₂.1⟩
      (Subtype.ext (ComposableArrows.ext₀ rfl)) (Subtype.ext (ComposableArrows.ext₀ rfl))
    have hma : (eM.map (underlyingPullback (G.map f))).edge = Ψ₁.app _ ea.edge :=
      Subtype.ext ((congrArg ((pullback (G.map f)).app _) heM).trans (hΨ₂ c f 1 _ xa
        ((ComposableArrows.ext₁ rfl rfl
          ((Category.id_comp _).trans (Category.comp_id _)).symm :
            underChain (ComposableArrows.mk₁ a') = ComposableArrows.mk₁ a).trans hxa.symm)
              fun j => by fin_cases j <;> exact hA').symm)
    have hmb : eN.edge = Ψ₁.app _ eb.edge :=
      Subtype.ext (heN.trans ((hΨ₂ c' (𝟙 c') 1 _ xb
        ((ComposableArrows.ext₁ rfl rfl
          ((Category.id_comp _).trans (Category.comp_id _)).symm :
            underChain (ComposableArrows.mk₁ b') = ComposableArrows.mk₁ b).trans hxb.symm)
              fun j => by fin_cases j <;> exact hB').trans (hid _)).symm)
    have hmem : ∀ {X Y Z : ObjectsUnder pr c'} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
        (hX : (pr.obj X.left).2 = FinPtd.of 1) (hY : (pr.obj Y.left).2 = FinPtd.of 1)
        (hZ : (pr.obj Z.left).2 = FinPtd.of 1),
        (pr.map φ.left).2 = eqToHom (hX.trans hY.symm) →
        (pr.map ψ.left).2 = eqToHom (hY.trans hZ.symm) →
        (ComposableArrows.mk₂ φ ψ : ComposableArrows (ObjectsUnder pr c') 2) ∈ S.obj (op ⦋2⦌) :=
      fun φ ψ hX hY hZ hφ hψ => (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
        ⟨SimplexCategory.σ 0 ≫ SimplexCategory.σ 0, by
          refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hΨ₁ _) _).symm
          refine ComposableArrows.ext₂ hX.symm hY.symm hZ.symm ?_ ?_
          · change 𝟙 _ = eqToHom hX.symm ≫ (pr.map φ.left).2 ≫ eqToHom hY.symm.symm
            rw [hφ]
            simp
          · change 𝟙 _ = eqToHom hY.symm ≫ (pr.map ψ.left).2 ≫ eqToHom hZ.symm.symm
            rw [hψ]
            simp⟩
    have hub : (pr.map (u ≫ b)).2 = eqToHom (a1.trans b1.symm) := by
      rw [Functor.map_comp, prod_comp, hu₂, hb₂.1]
      simp
    let ec : Edge va vb := Edge.mk ⟨ComposableArrows.mk₁ (u' ≫ b'), hpt _ a1 b1 hub⟩
      (Subtype.ext (ComposableArrows.ext₀ rfl)) (Subtype.ext (ComposableArrows.ext₀ rfl))
    have hab' : a' ≫ u' = u' ≫ b' := CostructuredArrow.hom_ext _ _ hab.symm
    let σ₁ : Edge.CompStruct eu eb ec := Edge.CompStruct.mk
      ⟨ComposableArrows.mk₂ u' b', hmem u' b' a1 b1 b1 hu₂ hb₂.1⟩
      (Subtype.ext (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
      (Subtype.ext (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
      (Subtype.ext (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
    let σ₂ : Edge.CompStruct ea eu ec := Edge.CompStruct.mk
      ⟨ComposableArrows.mk₂ a' u', hmem a' u' a1 a1 b1 ha₂.1 hu₂⟩
      (Subtype.ext (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
      (Subtype.ext (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
      (Subtype.ext (ComposableArrows.ext₁ rfl rfl
        (hab'.trans ((Category.id_comp _).trans (Category.comp_id _)).symm)))
    exact comm_of_compStruct Ψ₁ σ₂ σ₁ hva hvb hma rfl hmb

end DerivedGeometry

end
