import Canon.Lemmas.DerivedGeometry.MappingPrestack.LocalizationEdge
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.StronglyInitialEquivalence
import Canon.Lemmas.InfinityCat.UpwardClosed
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.ZeroCover

/-!
# The locus of a corepresented left fibration where a class is invertible

Let `P` be a left fibration over an infinity-category of algebras with a strongly initial point
`c`.  If an edge out of `c` lies over a coCartesian map of algebras that inverts a class
universally, its end is strongly initial among the points where the class is invertible.

## Main results

* `DerivedGeometry.exists_isStronglyInitial_unitLocus`: the criterion.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace InfinityCat

/-- The part of `X` over a full part of `Y` is a pullback. -/
theorem exists_isPullback_fullSubcomplex_preimage {X Y : SSet.{u}} (f : X ⟶ Y)
    (U : Set (Y _⦋0⦌)) :
    ∃ f' : (InfinityCat.fullSubcomplex X {x | f.app _ x ∈ U} : SSet.{u}) ⟶
        (InfinityCat.fullSubcomplex Y U : SSet.{u}),
      f' ≫ (InfinityCat.fullSubcomplex Y U).ι =
          (InfinityCat.fullSubcomplex X {x | f.app _ x ∈ U}).ι ≫ f ∧
        IsPullback (InfinityCat.fullSubcomplex X {x | f.app _ x ∈ U}).ι f' f
          (InfinityCat.fullSubcomplex Y U).ι := by
  have hf : Subcomplex.range ((InfinityCat.fullSubcomplex X {x | f.app _ x ∈ U}).ι ≫ f) ≤
      InfinityCat.fullSubcomplex Y U :=
    range_le_fullSubcomplex _ fun z ↦
      (vertex_mem_fullSubcomplex_iff (P := {x | f.app _ x ∈ U}) z.1).1 z.2
  refine ⟨Subcomplex.lift _ hf, Subcomplex.lift_ι _ _, IsPullback.of_isLimit'
    ⟨(Subcomplex.lift_ι _ _).symm⟩ (PullbackCone.IsLimit.mk _
      (fun s ↦ Subcomplex.lift s.fst (range_le_fullSubcomplex _ fun z ↦ ?_))
      (fun s ↦ Subcomplex.lift_ι _ _) (fun s ↦ ?_) fun s m hm _ ↦ ?_)⟩
  · show f.app _ (s.fst.app _ z) ∈ U
    exact Set.mem_of_eq_of_mem
      (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition (op ⦋0⦌)) z)
      ((vertex_mem_fullSubcomplex_iff (P := U) _).1 (s.snd.app _ z).2)
  · rw [← cancel_mono (InfinityCat.fullSubcomplex Y U).ι, Category.assoc, Subcomplex.lift_ι]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f) (Subcomplex.lift_ι _ _)).trans s.condition)
  · rw [← cancel_mono (InfinityCat.fullSubcomplex X {x | f.app _ x ∈ U}).ι, Subcomplex.lift_ι,
      hm]

namespace LeftLocalization

/-- An arrow out of a point is determined by its edge. -/
theorem slice_vertex_ext {S : SSet.{u}} {s : S _⦋0⦌} {a b : (slice s) _⦋0⦌}
    (h : (sliceEdge a).edge = (sliceEdge b).edge) : a = b := by
  apply SSet.yonedaEquiv.symm.injective
  refine slice_hom_ext ?_
  have hfst : fst (Δ[1] : SSet.{u}) Δ[0] ≫ lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [← Category.id_comp ((Δ[1] ◁ _) ≫ _), ← hfst, Category.assoc]
  refine Eq.trans (congrArg (fst _ _ ≫ ·) ?_)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hfst).trans (Category.id_comp _)))
  apply SSet.yonedaEquiv.injective
  have key : ∀ v : (slice s) _⦋0⦌, SSet.yonedaEquiv
      (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
        (Δ[1] ◁ SSet.yonedaEquiv.symm v) ≫ sliceEval s) = (sliceEdge v).edge := fun v ↦ by
    refine congrArg ((sliceEval s).app _) (Prod.ext ?_ ?_)
    · exact SSet.stdSimplex.ext _ _ fun _ ↦ rfl
    · exact congrArg (fun g ↦ (slice s).map g v) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
  rw [key, key, h]

end LeftLocalization

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))

/-- A property of the map on `π₀` of an edge, read on a degenerate edge followed by one with the
same simplex. -/
theorem edgeMap_id_comp_iff {s t u' t' : B _⦋0⦌}
    (F : ∀ {T : CommAlgCat.{u} k}, (pointRing π (𝟙 B) s ⟶ T) → Prop) (a : Edge s t)
    (ha : a.edge = (Edge.id s).edge) (m : Edge t u') (m' : Edge s t') (hm : m.edge = m'.edge) :
    F (edgeMap π a ≫ edgeMap π m) ↔ F (edgeMap π m') := by
  obtain rfl : s = t := (Edge.id s).tgt_eq.symm.trans ((congrArg (B.δ 0) ha).symm.trans a.tgt_eq)
  obtain rfl : a = Edge.id s := Edge.ext ha
  obtain rfl : u' = t' := m.tgt_eq.symm.trans ((congrArg (B.δ 0) hm).trans m'.tgt_eq)
  obtain rfl : m = m' := Edge.ext hm
  rw [show edgeMap π (Edge.id s) = 𝟙 _ from
    (congrArg nerve.homEquiv (Edge.map_id _ _)).trans (nerve.homEquiv_id _), Category.id_comp]

variable {P : SSet.{u + 1}} {p : P ⟶ B}

/-- Edges out of a strongly initial point give one map on `π₀`. -/
theorem pointMap_eq_of_isStronglyInitial [Quasicategory P] {c z : P _⦋0⦌} (hc : IsStronglyInitial c)
    (e e' : Edge c z) : pointMap π p e = pointMap π p e' := by
  obtain ⟨t⟩ := hc.nonempty_compStruct e (Edge.id z) e'
  have h : pointMap π p e ≫ pointMap π p (Edge.id z) = pointMap π p e' :=
    nerve.homEquiv_comp (t.map (p ≫ π))
  rwa [show pointMap π p (Edge.id z) = 𝟙 _ from
    (congrArg nerve.homEquiv (Edge.map_id _ _)).trans (nerve.homEquiv_id _),
    Category.comp_id] at h

/-- The points to which every edge from `c` sends the class to a unit. -/
def unitPoints (p : P ⟶ B) (c : P _⦋0⦌) (r : pointRing π p c) : Set (P _⦋0⦌) :=
  {z | ∀ e : Edge c z, IsUnit ((pointMap π p e).hom r)}

/-- **Initial points of the locus where a class is invertible.** -/
theorem exists_isStronglyInitial_unitLocus [Quasicategory B] [InnerFibration π]
    (hp : leftFibrations p) {c c' : P _⦋0⦌} (hc : IsStronglyInitial c) (l : Edge c c')
    (hco : IsCoCartesianEdge π (p.app _ l.edge)) {r : pointRing π p c}
    (hu : IsUnit ((pointMap π p l).hom r))
    (huniv : ∀ (T : CommAlgCat.{u} k) (g : pointRing π p c ⟶ T), IsUnit (g.hom r) →
      ∃! h, pointMap π p l ≫ h = g) :
    ∃ h : c' ∈ (InfinityCat.fullSubcomplex P (unitPoints π p c r)).obj (op ⦋0⦌),
      IsStronglyInitial (X := (InfinityCat.fullSubcomplex P (unitPoints π p c r) : SSet.{u + 1}))
        ⟨c', h⟩ := by
  have : InnerFibration p := hp.innerFibration
  have : Quasicategory P := quasicategory_of_innerFibration p
  obtain ⟨a₀, hend, ha₀, hi₀⟩ := exists_isStronglyInitial_slice π (p.app _ c)
  have hs := leftFibrations_sliceEnd (p.app _ c)
  have : Quasicategory (slice (p.app _ c)) := quasicategory_of_leftFibrations hs
  obtain ⟨e, he, hec⟩ := hs.exists_map_of_isStronglyInitial p hc a₀ hend
  have heq : IsEquivalence e := hp.isEquivalence_of_isStronglyInitial hs e he hc (hec ▸ hi₀)
  have ha : (sliceEdge (e.app _ c)).edge = (Edge.id (p.app _ c)).edge := by rw [hec, ha₀]
  have himg : ∀ {z : P _⦋0⦌} (w : Edge c z),
      ((w.map e).map (sliceEnd (p.app _ c))).edge = (w.map p).edge :=
    fun w ↦ congrArg (fun φ : P ⟶ B ↦ φ.app _ w.edge) he
  have hF : ∀ (F : ∀ {T : CommAlgCat.{u} k}, (pointRing π (𝟙 B) (p.app _ c) ⟶ T) → Prop)
      {z : P _⦋0⦌} (w : Edge c z),
      F (edgeMap π (sliceEdge (e.app _ z))) ↔ F (edgeMap π (w.map p)) := fun F {z} w ↦ by
    rw [← edgeMap_sliceEdge_comp π (w.map e)]
    exact edgeMap_id_comp_iff π F _ ha _ _ (himg w)
  have hset : unitPoints π p c r =
      {z | e.app _ z ∈ unitArrows π ![(r : pointRing π (𝟙 B) (p.app _ c))]} := Set.ext fun z ↦ by
    obtain ⟨w⟩ := hc.nonempty_edge z
    have h := hF (fun g ↦ IsUnit (g.hom r)) w
    exact ⟨fun hz ↦ ⟨0, h.2 (hz w)⟩, fun ⟨i, hi⟩ w' ↦ by
      fin_cases i
      rw [pointMap_eq_of_isStronglyInitial π hc w' w]
      exact h.1 hi⟩
  -- the arrow of the end is coCartesian and inverts the class universally
  have hd : IsCoCartesianEdge π (sliceDiagonal (l.map e)).edge := by
    obtain ⟨t⟩ := nonempty_compStruct_upper (l.map e)
    refine t.d₁ ▸ IsCoCartesianEdge.long_of_triangle inferInstance t.simplex ?_ ?_
    · rw [t.d₂, ha]
      exact isCoCartesianEdge_of_isInvertibleEdge inferInstance _
        ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
    · rw [t.d₀, himg l]
      exact hco
  have hco' : IsCoCartesianEdge π (sliceEdge (e.app _ c')).edge := by
    obtain ⟨t⟩ := nonempty_compStruct_lower (l.map e)
    refine t.d₀ ▸ IsCoCartesianEdge.second_of_triangle inferInstance t.simplex ?_ (t.d₁.symm ▸ hd)
    rw [t.d₂]
    exact isCoCartesianEdge_of_isInvertibleEdge inferInstance _
      ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
  obtain ⟨a', ha', hae', hi'⟩ := exists_isStronglyInitial_unitArrows π (sliceEdge (e.app _ c')) hco'
    r ((hF (fun g ↦ IsUnit (g.hom r)) l).2 hu)
    ((hF (fun f ↦ ∀ (T : CommAlgCat.{u} k) (g : pointRing π (𝟙 B) (p.app _ c) ⟶ T),
      IsUnit (g.hom r) → ∃! h, f ≫ h = g) l).2 huniv)
  obtain rfl : a' = e.app _ c' := slice_vertex_ext hae'
  rw [hset]
  obtain ⟨e', he', sq⟩ := exists_isPullback_fullSubcomplex_preimage e
    (unitArrows π ![(r : pointRing π (𝟙 B) (p.app _ c))])
  obtain ⟨-, -, G, -, hG⟩ := id heq
  have hι := InfinityCat.leftFibrations_fullSubcomplex_ι
    (unitArrows π ![(r : pointRing π (𝟙 B) (p.app _ c))]) fun _ _ w ↦ mem_unitArrows_of_edge π w
  have he'eq := ((leftFibrations.isCoCartesianFibration hι).exists_isEquivalence_lift_of_isPullback
    sq.flip heq hG.symm).1
  refine ⟨(vertex_mem_fullSubcomplex_iff _).2 ha', he'eq.isStronglyInitial_of_app ?_⟩
  exact (congrArg IsStronglyInitial (Subtype.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app he' (op ⦋0⦌)) _))).mpr hi'

end DerivedGeometry
