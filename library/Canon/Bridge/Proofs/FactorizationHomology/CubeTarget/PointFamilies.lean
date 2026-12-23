import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibrewiseCartesian.CoreFibration
import Canon.Bridge.Proofs.InfinityCat.CoherentNerveHom.Spine
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.FibreOverContractible
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PointwiseCore

/-!
# Families of points and maps with fixed vertices

Let parts of a quasicategory be given, one for each vertex of a simplex, which extend along
monomorphisms and have invertible edges.  The families of their points are a contractible Kan
complex, so whenever restriction to the vertices is a Kan fibration from a space of maps to these
families, the maps with fixed values at the vertices include into the space by a weak equivalence.

## Main definitions

* `SSet.vertexSet k`, `SSet.ofVertexFamily`: the vertices of a simplex and maps out of them.
* `SSet.pointsPart O`: the families of points of the parts.
* `SSet.restrictVertices`: restriction to the vertices, on cores.

## Main results

* `SSet.rlp_pointsPart`
* `SSet.isWeakEquivalence_preimage_chainsAt_ι`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory MonoidalClosed InfinityCat
  HomotopicalAlgebra SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace SSet

variable {X B : SSet.{0}} {k : ℕ}

/-- The vertices of a simplex. -/
def vertexSet (k : ℕ) : (Δ[k] : SSet.{0}).Subcomplex where
  obj _ := {t | ∀ i, (stdSimplex.objEquiv t).toOrderHom i = (stdSimplex.objEquiv t).toOrderHom 0}
  map _ _ ht _ := (ht _).trans (ht _).symm

/-- A vertex of a simplex, among its vertices. -/
def vertexSetPoint (r : Fin (k + 1)) : (vertexSet k : SSet.{0}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm r, fun i ↦
    congrArg _ (Subsingleton.elim (α := Fin 1) i 0)⟩

/-- A family of maps, as a map out of the vertices of a simplex. -/
def ofVertexFamily (w : Fin (k + 1) → (B ⟶ X)) : (vertexSet k : SSet.{0}) ⊗ B ⟶ X where
  app d := ↾fun p ↦ (w ((stdSimplex.objEquiv p.1.1).toOrderHom 0)).app d p.2
  naturality d d' g := ConcreteCategory.hom_ext _ _ fun p ↦ by
    show (w ((stdSimplex.objEquiv p.1.1).toOrderHom (g.unop.toOrderHom 0))).app d' (B.map g p.2) =
      X.map g ((w ((stdSimplex.objEquiv p.1.1).toOrderHom 0)).app d p.2)
    rw [p.1.2 (g.unop.toOrderHom 0)]
    exact NatTrans.naturality_apply (w ((stdSimplex.objEquiv p.1.1).toOrderHom 0)) g p.2

theorem curry_ofVertexFamily_evalVertex (w : Fin (k + 1) → (B ⟶ X)) (r : Fin (k + 1)) :
    curry (ofVertexFamily w) ≫ Canon.evalVertex (vertexSetPoint r) X = w r := by
  rw [Canon.comp_evalVertex, uncurry_curry]
  rfl

/-- Maps out of the vertices are determined by their values at the vertices. -/
theorem hom_ext_vertices {u u' : B ⟶ (ihom (vertexSet k : SSet.{0})).obj X}
    (h : ∀ r, u ≫ Canon.evalVertex (vertexSetPoint r) X = u' ≫ Canon.evalVertex (vertexSetPoint r) X) :
    u = u' := by
  refine uncurry_injective (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨t, b⟩ ↦ ?_)
  have e : ∀ r, lift (SSet.const (vertexSetPoint r)) (𝟙 B) ≫ uncurry u =
      lift (SSet.const (vertexSetPoint r)) (𝟙 B) ≫ uncurry u' := fun r ↦
    (Canon.comp_evalVertex u _).symm.trans ((h r).trans (Canon.comp_evalVertex u' _))
  have ht : t = (SSet.const (X := B) (vertexSetPoint ((stdSimplex.objEquiv t.1).toOrderHom 0))).app d b :=
    Subtype.ext (stdSimplex.ext _ _ t.2)
  rw [ht]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (e _) d) b

variable [Quasicategory X] (O : Fin (k + 1) → X.Subcomplex)

/-- The families of points of the parts. -/
def pointsPart : ((InfinityCat.core ((ihom (vertexSet k : SSet.{0})).obj X) :
    SSet.{0})).Subcomplex where
  obj d := {σ | ∀ r, (Canon.evalVertex (vertexSetPoint r) X).app d σ.1 ∈ (O r).obj d}
  map {d d'} g σ hσ r := by
    have h := NatTrans.naturality_apply (Canon.evalVertex (vertexSetPoint r) X) g σ.1
    exact Set.mem_of_eq_of_mem h ((O r).map g (hσ r))

/-- The value of a family of points at a vertex. -/
abbrev pointsEval (r : Fin (k + 1)) : (pointsPart O : SSet.{0}) ⟶ X :=
  (pointsPart O).ι ≫ (InfinityCat.core _).ι ≫ Canon.evalVertex (vertexSetPoint r) X

variable {O}

omit [Quasicategory X] in
/-- Maps to the families of points are determined by their values at the vertices. -/
theorem pointsPart_hom_ext {u u' : B ⟶ (pointsPart O : SSet.{0})}
    (h : ∀ r, u ≫ pointsEval O r = u' ≫ pointsEval O r) : u = u' :=
  (cancel_mono (pointsPart O).ι).1 ((cancel_mono (InfinityCat.core _).ι).1
    (hom_ext_vertices fun r ↦ by simpa only [pointsEval, Category.assoc] using h r))

omit [Quasicategory X] in
/-- A map to the families which has values in the parts lands in the families of their points. -/
theorem range_le_pointsPart
    (u : B ⟶ (InfinityCat.core ((ihom (vertexSet k : SSet.{0})).obj X) : SSet.{0}))
    (h : ∀ r, Subcomplex.range
      (u ≫ (InfinityCat.core _).ι ≫ Canon.evalVertex (vertexSetPoint r) X) ≤ O r) :
    Subcomplex.range u ≤ pointsPart O := by
  rintro d _ ⟨b, rfl⟩ r
  exact h r d ⟨b, rfl⟩

omit [Quasicategory X] in
/-- The values of the families of points lie in the parts. -/
theorem range_comp_pointsEval_le (u : B ⟶ (pointsPart O : SSet.{0})) (r : Fin (k + 1)) :
    Subcomplex.range (u ≫ pointsEval O r) ≤ O r := by
  rintro d _ ⟨b, rfl⟩
  exact (u.app d b).2 r

variable (hO : ∀ r (e : X _⦋1⦌), e ∈ (O r).obj (op ⦋1⦌) → InfinityCat.IsInvertibleEdge (Edge.mk' e))

include hO

/-- A family of maps to the parts, as a map to the families of points. -/
theorem exists_toPointsPart (w : ∀ r, B ⟶ O r) :
    ∃ L : B ⟶ (pointsPart O : SSet.{0}), ∀ r, L ≫ pointsEval O r = w r ≫ (O r).ι := by
  let G := ofVertexFamily fun r ↦ w r ≫ (O r).ι
  have hG : ∀ (a : (vertexSet k : SSet.{0}) _⦋0⦌) (c : B _⦋1⦌),
      IsEquivalenceEdge_o (Edge.mk' (G.app _ ((vertexSet k : SSet.{0}).σ 0 a, c))) :=
    fun a c ↦ (isInvertibleEdge_iff_isEquivalenceEdge _).1
      (hO _ _ ((w _).app (op ⦋1⦌) c).2)
  have hcore : Subcomplex.range (curry G) ≤
      InfinityCat.core ((ihom (vertexSet k : SSet.{0})).obj X) :=
    (range_le_core_ihom G hG).trans (InfinityCat.core_eq_core _).ge
  have h := curry_ofVertexFamily_evalVertex fun r ↦ w r ≫ (O r).ι
  refine ⟨Subcomplex.lift (Subcomplex.lift (curry G) hcore) ?_, fun r ↦ ?_⟩
  · rintro l _ ⟨c, rfl⟩ r
    show (curry G ≫ Canon.evalVertex (vertexSetPoint r) X).app l c ∈ (O r).obj l
    rw [h r]
    exact ((w r).app l c).2
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans (h r))))

variable (hrlp : ∀ r, (MorphismProperty.monomorphisms SSet.{0}).rlp
  (Limits.terminal.from (O r : SSet.{0})))

include hrlp

/-- The families of points extend along monomorphisms. -/
theorem rlp_pointsPart :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (Limits.terminal.from (pointsPart O : SSet.{0})) := by
  intro K B i hi
  refine ⟨fun {u v} sq ↦ ?_⟩
  let ur : ∀ r, K ⟶ O r := fun r ↦
    Subcomplex.lift (u ≫ pointsEval O r) (by
      rintro l _ ⟨c, rfl⟩
      exact (u.app l c).2 r)
  have sqr : ∀ r, CommSq (ur r) i (Limits.terminal.from _) (Limits.terminal.from B) := fun r ↦
    ⟨Limits.terminal.hom_ext _ _⟩
  have := fun r ↦ hrlp r i hi
  obtain ⟨L, hL⟩ := exists_toPointsPart hO fun r ↦ (sqr r).lift
  exact ⟨⟨{
    l := L
    fac_left := pointsPart_hom_ext fun r ↦ by
      rw [Category.assoc, hL, CommSq.fac_left_assoc]
      exact Subcomplex.lift_ι _ _
    fac_right := Limits.terminal.hom_ext _ _ }⟩⟩

theorem kanComplex_pointsPart : SSet.KanComplex (pointsPart O : SSet.{0}) :=
  (SSet.modelCategoryQuillen.fibration_iff _).2 fun _ _ j hj ↦
    rlp_pointsPart hO hrlp j (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj)

theorem isWeakEquivalence_from_pointsPart :
    Canon.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from (pointsPart O : SSet.{0})) := by
  have := Limits.isIso_of_isTerminal stdSimplex.isTerminalObj₀ Limits.terminalIsTerminal
    (Limits.terminal.from (Δ[0] : SSet.{0}))
  refine (Canon.IsWeakEquivalence.comp_iff_left
    (Canon.IsWeakEquivalence.of_isIso (Limits.terminal.from (Δ[0] : SSet.{0})))).1 ?_
  rw [Limits.terminal.comp_from]
  exact Canon.IsWeakEquivalence.of_rlp (rlp_pointsPart hO hrlp)

omit hO hrlp

variable (X k) in
/-- Restriction to the vertices, on cores. -/
abbrev restrictVertices :
    (InfinityCat.core ((ihom (Δ[k] : SSet.{0})).obj X) : SSet.{0}) ⟶
      (InfinityCat.core ((ihom (vertexSet k : SSet.{0})).obj X) : SSet.{0}) :=
  InfinityCat.coreMap ((MonoidalClosed.pre (vertexSet k).ι).app X)

/-- Restriction to the vertices is a Kan fibration of cores. -/
theorem fibration_restrictVertices : Fibration (restrictVertices X k) :=
  have := fibration_coreMap_pre_ι (S := X) (vertexSet k)
  InfinityCat.fibration_coreMap_of_fibration _

omit [Quasicategory X] in
/-- The value at a vertex after restriction to the vertices. -/
theorem restrictVertices_evalVertex (r : Fin (k + 1)) :
    restrictVertices X k ≫ (InfinityCat.core _).ι ≫ Canon.evalVertex (vertexSetPoint r) X =
      (InfinityCat.core _).ι ≫ Canon.evalVertex (stdSimplex.obj₀Equiv.symm r) X := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (InfinityCat.coreMap_ι _)).trans ?_)
  exact (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Canon.pre_evalVertex (vertexSet k).ι (vertexSetPoint r) X))

include hO hrlp

/-- **Fixing the vertices.** If restriction to the vertices is a Kan fibration from a space of
maps to the families of points, the maps with given values at the vertices include into this space
by a weak equivalence. -/
theorem isWeakEquivalence_preimage_chainsAt_ι {P : SSet.{0}}
    (q : P ⟶ (InfinityCat.core ((ihom (Δ[k] : SSet.{0})).obj X) : SSet.{0}))
    (t : P ⟶ (pointsPart O : SSet.{0})) (ht : t ≫ (pointsPart O).ι = q ≫ restrictVertices X k)
    [Fibration t] (v : Fin (k + 1) → X _⦋0⦌) (hv : ∀ r, v r ∈ (O r).obj (op ⦋0⦌)) :
    Canon.IsWeakEquivalence ((chainsAt X v).preimage (q ≫ (InfinityCat.core _).ι)).ι := by
  obtain ⟨c, hc⟩ := exists_toPointsPart hO
    fun r ↦ Subcomplex.lift (SSet.const (X := (Δ[0] : SSet.{0})) (v r)) (by
      rintro l _ ⟨z, rfl⟩
      exact (O r).map _ (hv r))
  have hc' : ∀ r, c ≫ pointsEval O r = SSet.const (v r) := fun r ↦
    (hc r).trans (Subcomplex.lift_ι _ _)
  let v₀ := yonedaEquiv c
  have hv₀ : SSet.const v₀ = c := yonedaEquiv.injective (yonedaEquiv_const _)
  have hev : ∀ r, t ≫ pointsEval O r =
      q ≫ (InfinityCat.core _).ι ≫ Canon.evalVertex (stdSimplex.obj₀Equiv.symm r) X := fun r ↦ by
    rw [pointsEval, reassoc_of% ht, restrictVertices_evalVertex]
  let F := (chainsAt X v).preimage (q ≫ (InfinityCat.core _).ι)
  have hfix : ∀ r, F.ι ≫ q ≫ (InfinityCat.core _).ι ≫
      Canon.evalVertex (stdSimplex.obj₀Equiv.symm r) X = SSet.const (v r) := fun r ↦ by
    rw [← Category.assoc q, ← Subcomplex.fromPreimage_ι_assoc, chainsAt_ι_evalVertex, comp_const]
  have := kanComplex_pointsPart hO hrlp
  refine Canon.isWeakEquivalence_of_isPullback_const (isWeakEquivalence_from_pointsPart hO hrlp)
    (p := t) (x := v₀) ?_
  refine IsPullback.of_isLimit' ⟨pointsPart_hom_ext fun r ↦ ?_⟩ ?_
  · rw [Category.assoc, Category.assoc, hev, hfix]
    exact ((congrArg (fun a ↦ _ ≫ a ≫ pointsEval O r) hv₀).trans
      ((congrArg (_ ≫ ·) (hc' r)).trans (comp_const _ _))).symm
  refine Limits.PullbackCone.IsLimit.mk _ (fun s ↦ Subcomplex.lift s.fst ?_)
    (fun s ↦ Subcomplex.lift_ι _ _) (fun s ↦ stdSimplex.isTerminalObj₀.hom_ext _ _)
    fun s m hm _ ↦ (cancel_mono (Subcomplex.ι _)).1 (hm.trans (Subcomplex.lift_ι _ _).symm)
  rintro d _ ⟨b, rfl⟩ r
  have e : s.fst ≫ q ≫ (InfinityCat.core _).ι ≫
      Canon.evalVertex (stdSimplex.obj₀Equiv.symm r) X = SSet.const (v r) := by
    rw [← hev, ← Category.assoc, s.condition, Category.assoc]
    exact (congrArg (fun a ↦ s.snd ≫ a ≫ pointsEval O r) hv₀).trans
      ((congrArg (s.snd ≫ ·) (hc' r)).trans (comp_const _ _))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e d) b

end SSet

end
