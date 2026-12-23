import Canon.CobordismLow.Structured.Proofs.SmallSimplices.OpenCover
import Canon.CobordismLurie.TopologicalEquivariant.Proofs.Setup
import Canon.Lemmas.CobordismLow.Equivariant.SingularOrbits
import Canon.Lemmas.CobordismLurie.Equivariant.Kan
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.InfinityCat.SingularKan

/-!
# Extended and standard parameters, and equivariant homotopies between lifts

Restricting the parameters of continuous equivariant maps to the standard simplices is a weak
homotopy equivalence, as the extended simplex retracts onto the standard simplex and the
hyperplanes of its faces, for all points of the source at once.  For a principal bundle the
composition with restriction to standard simplices is one on equivariant maps of singular
complexes, and two lifts through an equivariant weak homotopy equivalence are joined by an edge of
equivariant maps.

## Main results

* `CobordismLurie.TopEq.isWeakEquivalence_restrict`
* `CobordismLurie.TopEq.isWeakEquivalence_postcomp_toSing`
* `CobordismLurie.TopEq.exists_equivariant_homotopy`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Topology

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismLurie.TopEq

attribute [local instance] singModObj isModHom_toSing

/-- Continuous data on the standard simplex and on the hyperplanes of its faces, depending on a
parameter, extend to the extended simplex: the retraction does not depend on the parameter, and
each value of the extension is a value of the data at the same parameter, chosen uniformly. -/
theorem exists_extension_param {l : ℕ} {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (g : C(P × Simplex (l + 1), X)) (σ : Fin (l + 2) → C(P × ExtSimplex l, X))
    (hσ : ∀ (j k : Fin (l + 2)) (p : P) (y : ExtSimplex (l + 1)), y.1 j = 0 → y.1 k = 0 →
      σ j (p, ExtSimplex.faceProj j y) = σ k (p, ExtSimplex.faceProj k y))
    (hg : ∀ (j : Fin (l + 2)) (p : P) (y : Simplex (l + 1)), y.1 j = 0 →
      g (p, y) = σ j (p, ExtSimplex.faceProj j (ExtSimplex.ofStdSimplex y))) :
    ∃ τ : C(P × ExtSimplex (l + 1), X), (∀ p y, τ (p, ExtSimplex.ofStdSimplex y) = g (p, y)) ∧
      (∀ j p z, τ (p, ExtSimplex.map j.succAbove z) = σ j (p, z)) ∧
      ∀ x, (∃ y, ∀ p, τ (p, x) = g (p, y)) ∨ ∃ j z, ∀ p, τ (p, x) = σ j (p, z) := by
  classical
  let h : P → ExtSimplex (l + 1) → X := fun p y =>
    if hy : ∀ k, 0 ≤ y.1 k then g (p, ⟨y.1, hy, y.2⟩)
    else if hk : ∃ k, y.1 k = 0 then σ hk.choose (p, ExtSimplex.faceProj hk.choose y)
    else g (p, ⟨Pi.single 0 1, single_mem_stdSimplex ℝ (0 : Fin (l + 2))⟩)
  have hpos : ∀ p (y : ExtSimplex (l + 1)) (hy : ∀ k, 0 ≤ y.1 k),
      h p y = g (p, ⟨y.1, hy, y.2⟩) := fun p y hy => dif_pos hy
  have hzero : ∀ p (y : ExtSimplex (l + 1)) (j : Fin (l + 2)), y.1 j = 0 →
      h p y = σ j (p, ExtSimplex.faceProj j y) := by
    intro p y j hj
    by_cases hy : ∀ k, 0 ≤ y.1 k
    · exact (hpos p y hy).trans (hg j p ⟨y.1, hy, y.2⟩ hj)
    · have hk : ∃ k, y.1 k = 0 := ⟨j, hj⟩
      exact ((dif_neg hy).trans (dif_pos hk)).trans (hσ _ _ p y hk.choose_spec hj)
  let R : P × ExtSimplex (l + 1) → ExtSimplex (l + 1) := fun q =>
    CobordismLow.simplexRetract q.2
  have hR : Continuous R := CobordismLow.continuous_simplexRetract.comp continuous_snd
  have hRk : ∀ k, Continuous fun q => (R q).1 k := fun k =>
    (continuous_apply k).comp (continuous_subtype_val.comp hR)
  let C : Option (Fin (l + 2)) → Set (P × ExtSimplex (l + 1)) := fun o =>
    o.elim {q | ∀ k, 0 ≤ (R q).1 k} fun j => {q | (R q).1 j = 0}
  have hc : Continuous fun q => h q.1 (R q) := by
    refine LocallyFinite.continuous (f := C) (locallyFinite_of_finite _)
      (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_) (fun o => ?_) fun o => ?_
    · rcases CobordismLow.simplexRetract_mem x.2 with hx | ⟨k, hk⟩
      · exact ⟨none, hx⟩
      · exact ⟨some k, hk⟩
    · cases o with
      | none =>
        simp only [C, Option.elim_none, Set.ofPred_forall]
        exact isClosed_iInter fun k => isClosed_le continuous_const (hRk k)
      | some j => exact isClosed_eq (hRk j) continuous_const
    · cases o with
      | none =>
        rw [continuousOn_iff_continuous_domRestrict]
        refine (g.continuous.comp (((continuous_fst.comp continuous_subtype_val)).prodMk
          (Continuous.subtype_mk ((continuous_subtype_val.comp hR).comp continuous_subtype_val)
            fun x => ⟨x.2, (R x.1).2⟩))).congr fun x => (hpos x.1.1 (R x.1) x.2).symm
      | some j =>
        exact ((σ j).continuous.comp (continuous_fst.prodMk
          ((ExtSimplex.continuous_faceProj j).comp hR))).continuousOn.congr
            fun x hx => hzero x.1 (R x) j hx
  refine ⟨⟨fun q => h q.1 (R q), hc⟩, fun p y => ?_, fun j p z => ?_, fun x => ?_⟩
  · change h p (CobordismLow.simplexRetract (ExtSimplex.ofStdSimplex y)) = g (p, y)
    rw [CobordismLow.simplexRetract_of_nonneg y.2.1]
    exact hpos _ _ y.2.1
  · have h0 := ExtSimplex.map_succAbove_val_self j z
    change h p (CobordismLow.simplexRetract (ExtSimplex.map j.succAbove z)) = σ j (p, z)
    rw [CobordismLow.simplexRetract_of_eq_zero h0, hzero _ _ j h0, ExtSimplex.faceProj_map]
  · rcases CobordismLow.simplexRetract_mem x with hx | ⟨k, hk⟩
    · exact Or.inl ⟨_, fun p => hpos p _ hx⟩
    · exact Or.inr ⟨_, _, fun p => hzero p _ k hk⟩

section Restrict

variable {G P Y : Type} [Group G] [TopologicalSpace P] [TopologicalSpace Y] [MulAction G P]
  [MulAction G Y]

/-- The values of equivariant maps at a point, as simplices of `Y`. -/
def evalPoint (p : P) : topEquivariantHom G P Y ⟶
    (CobordismLow.extSub (Set.univ : Set Y)).toSSet where
  app n := ↾fun f =>
    ⟨(f.1.comp ((ContinuousMap.const _ p).prodMk (ContinuousMap.id _)) :
      C(ExtSimplex n.unop.len, Y)), fun _ => Set.mem_univ _⟩
  naturality _ _ _ := rfl

/-- Restriction to standard simplices lifts against the boundary inclusions. -/
theorem hasLiftingProperty_restrict (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι (restrict G P Y) := by
  refine ⟨fun {f b} sq => ?_⟩
  let t : (stdHom G P Y) _⦋n⦌ := SSet.yonedaEquiv b
  obtain _ | n := n
  · let F : (topEquivariantHom G P Y) _⦋0⦌ :=
      ⟨t.1.comp ((ContinuousMap.id P).prodMap
        ⟨ExtSimplex.toStdSimplex, ExtSimplex.continuous_toStdSimplex⟩),
        fun g p s => t.2 g p _⟩
    refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm F, SSet.boundary.hom_ext₀, ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    exact congrArg (fun z => t.1 (x.1, z)) (ExtSimplex.toStdSimplex_ofStdSimplex x.2)
  · let a : Fin (n + 2) → (topEquivariantHom G P Y) _⦋n⦌ := fun j =>
      SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)
    have hga : ∀ (j : Fin (n + 2)) (p : P) (z : Simplex n),
        t.1 (p, stdSimplex.map j.succAbove z) = (a j).1 (p, ExtSimplex.ofStdSimplex z) := by
      intro j p z
      have h : SSet.stdSimplex.δ j ≫ b = SSet.boundary.ι j ≫ f ≫ restrict G P Y := by
        rw [sq.w, ← Category.assoc, SSet.boundary.ι_ι]
      have h2 := congrArg SSet.yonedaEquiv h
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp] at h2
      exact congrArg (fun k : (stdHom G P Y) _⦋n⦌ => k.1 (p, z)) h2
    have hg : ∀ (j : Fin (n + 2)) (p : P) (y : Simplex (n + 1)), y.1 j = 0 →
        t.1 (p, y) = (a j).1 (p, ExtSimplex.faceProj j (ExtSimplex.ofStdSimplex y)) := by
      intro j p y hy
      let u := ExtSimplex.faceProj j (ExtSimplex.ofStdSimplex y)
      have hu : ExtSimplex.map j.succAbove u = ExtSimplex.ofStdSimplex y :=
        ExtSimplex.map_faceProj j _ hy
      have hpos : ∀ i, 0 ≤ u.1 i := fun i => by
        rw [← ExtSimplex.map_succAbove_val_succAbove j u i, hu]
        exact y.2.1 _
      let z : Simplex n := ⟨u.1, hpos, u.2⟩
      have hz : stdSimplex.map j.succAbove z = y :=
        Subtype.ext ((congrArg Subtype.val (ExtSimplex.map_ofStdSimplex j.succAbove z)).symm.trans
          (congrArg Subtype.val hu))
      conv_lhs => rw [← hz]
      exact hga j p z
    obtain ⟨τ, hτg, hτa, hτ⟩ := exists_extension_param t.1 (fun j => (a j).1)
      (fun j k p y hj hk => CobordismLow.boundaryFace_faceProj_eq (Set.univ : Set Y)
        (f ≫ evalPoint p) j k y hj hk) hg
    let F : (topEquivariantHom G P Y) _⦋n + 1⦌ := ⟨τ, fun g p x => by
      rcases hτ x with ⟨y, hy⟩ | ⟨j, z, hz⟩
      · rw [hy, hy]
        exact t.2 g p y
      · rw [hz, hz]
        exact (a j).2 g p z⟩
    refine CommSq.HasLift.mk'
      { l := SSet.yonedaEquiv.symm F
        fac_left := SSet.boundary.hom_ext fun j => ?_
        fac_right := ?_ }
    · apply SSet.yonedaEquiv.injective
      rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply]
      exact Subtype.ext (ContinuousMap.ext fun x => hτa j x.1 x.2)
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact Subtype.ext (ContinuousMap.ext fun x => hτg x.1 x.2)

/-- **Restriction of the parameters to standard simplices is a weak equivalence.** -/
theorem isWeakEquivalence_restrict : IsWeakEquivalence (restrict G P Y) := by
  have h : (MorphismProperty.monomorphisms SSet.{0}).rlp (restrict G P Y) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact hasLiftingProperty_restrict n
  exact CobordismLow.isWeakEquivalence_of_rlp fun i _ =>
    h i (MorphismProperty.monomorphisms.infer_property i)

end Restrict

section Lifts

variable {G P X Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace P]
  [TopologicalSpace X] [TopologicalSpace Y] [MulAction G P] [ContinuousSMul G P] [MulAction G Y]
  [ContinuousSMul G Y] {π : P → X} (h : IsPrincipalBundle G π)

include h

/-- **Composition with restriction to standard simplices is a weak equivalence of equivariant
maps.** -/
theorem isWeakEquivalence_postcomp_toSing :
    IsWeakEquivalence
      (CobordismLow.equivariantPostcomp (G := ext G) (ext P) (extSing.toSing Y)) := by
  have := extSing.kanComplex (X := Y)
  exact CobordismLow.isWeakEquivalence_equivariantPostcomp
    (CobordismLow.smulApp_extSing_injective h) (extSing.toSing Y)
    (CobordismLow.isWeakEquivalence_toSing Y)

/-- **Two lifts through an equivariant weak equivalence are joined by an edge of equivariant
maps.** -/
theorem exists_equivariant_homotopy {W : Type} [TopologicalSpace W] [MulAction G W]
    [ContinuousSMul G W] (q : C(W, P)) (hq : ∀ (g : G) w, q (g • w) = g • q w)
    (hwe : IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom q)))
    (U V : (equivariantHom (ext G) (ext P) (sing W)).toSSet _⦋0⦌)
    (hUV : ∀ c b (σ : (ext P).obj c) z,
      q ((TopCat.of W).toSSetObjEquiv c (U.1.app c b σ) z) =
        q ((TopCat.of W).toSSetObjEquiv c (V.1.app c b σ) z)) :
    ∃ e : (equivariantHom (ext G) (ext P) (sing W)).toSSet _⦋1⦌,
      SimplicialObject.δ (equivariantHom (ext G) (ext P) (sing W)).toSSet 1 e = U ∧
        SimplicialObject.δ (equivariantHom (ext G) (ext P) (sing W)).toSSet 0 e = V := by
  let φ : sing W ⟶ sing P := TopCat.toSSet.map (TopCat.ofHom q)
  have hφ : IsModHom (ext G) φ := by
    refine (isModHom_iff_smulApp (ext G) _ _ φ).2 fun n g w => ?_
    apply ((TopCat.of P).toSSetObjEquiv n).injective
    refine ContinuousMap.ext fun x => ?_
    refine Eq.trans ?_ (toSSetObjEquiv_smulSing G P n g _ x).symm
    exact (congrArg q (toSSetObjEquiv_smulSing G W n g w x)).trans (hq _ _)
  have hfree := CobordismLow.smulApp_extSing_injective h
  have hw := CobordismLow.isWeakEquivalence_equivariantPostcomp (G := ext G) hfree φ hwe
  have hK : SSet.KanComplex (equivariantHom (ext G) (ext P) (sing W)).toSSet :=
    CobordismLurie.Equivariant.kanComplex_equivariantHom hfree
  have hUV' : (CobordismLow.equivariantPostcomp (G := ext G) (ext P) φ).app _ U =
      (CobordismLow.equivariantPostcomp (G := ext G) (ext P) φ).app _ V := by
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext σ
    apply ((TopCat.of P).toSSetObjEquiv c).injective
    exact ContinuousMap.ext fun z => hUV c b σ z
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ (hw.bijective_mapπ₀.1
    (a₁ := SSet.π₀.mk U) (a₂ := SSet.π₀.mk V)
    (by rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hUV']))
  exact ⟨e.edge, e.src_eq, e.tgt_eq⟩

end Lifts

end CobordismLurie.TopEq
