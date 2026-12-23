/-
The algebra of a collar-gluing sends disjoint unions to disjoint unions.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision
import Canon.Lemmas.FactorizationHomology.IntervalRestriction
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.OperadicNerveFibreOver
import Canon.Lemmas.StratifiedFactorization.ExhaustiveEdge
import Canon.Lemmas.Topology.Conical.Exhaustive
import Canon.Lemmas.Topology.Conical.FamilyFibre

/-!
# The algebra of a collar-gluing is an algebra on the interval

The algebra of a collar-gluing carries disjoint unions of disc-like open subsets to exhaustive
morphisms of families, whose edges are coCartesian.  So, composed with a symmetric monoidal
functor, it is an algebra on `[-1, 1]` as soon as isotopy equivalences go to equivalences.  The
cocone of inclusions is a natural family of morphisms to the manifold with images the preimages.

## Main results

* `BManifold.exists_legs`
* `BManifold.isAlgebra_collarAlgebra_comp`, `BManifold.isModulePair_collarAlgebra_comp`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat Set
open Topology.SnglrFam (SendsPoint)
open FactorizationHomology.IntervalOp (Fam Disc)

noncomputable section

namespace BManifold

section Nerve

universe v u

variable {J D : Type u} [Category.{v} J] [Category.{v} D]

/-- Functors with the same nerve are equal. -/
theorem eq_of_nerveMap_eq {F G : J ⥤ D} (h : nerveMap F = nerveMap G) : F = G := by
  refine CategoryTheory.Functor.ext (fun j => ?_) fun j j' f => ?_
  · exact congrArg (fun φ : nerve J ⟶ nerve D =>
      nerveEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm j))) h
  · have h' := congrArg (fun φ : nerve J ⟶ nerve D =>
      φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) h
    exact (Arrow.mk_eq_mk_iff _ _).1 (congrArg ComposableArrows.arrowEquiv
      (((nerveMap_app_mk₁ F f).symm.trans h').trans (nerveMap_app_mk₁ G f))) |>.2.2

end Nerve

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}

/-- The forgetful map to families of singular manifolds. -/
abbrev toFam : mfldTensor B P ⟶ snglrTensorNerve :=
  alongMembers.toBase _ _ _

/-- Maps into the nerve of families are determined in the coherent nerve. -/
theorem ofNerve_cancel {K : SSet.{1}} {s t : K ⟶ nerve SnglrFam}
    (h : s ≫ CoherentNerve.ofNerve SnglrFam = t ≫ CoherentNerve.ofNerve SnglrFam) : s = t := by
  ext d x
  exact CoherentNerve.ofNerve_app_injective SnglrFam d
    (congrArg (fun φ : K ⟶ SimplicialNerve SnglrFam => φ.app d x) h)

/-- Families of embeddings lie over pointed finite sets by their maps of indices. -/
theorem ofNerve_proj :
    CoherentNerve.ofNerve SnglrFam ≫ snglrTensorNerve.proj =
      nerveMap SnglrFam.indexFunctor := by
  ext d x
  exact CoherentNerve.toNerveApp_ofOrderFunctor SnglrFam.isConstantOnEdges_indexFunctor _ x

/-- The points in the images of the embeddings of the morphism of an edge between two vertices
of families. -/
theorem exists_sendsPoint_edge_iff {X N : SnglrFam} (g : X ⟶ N) {b : snglrTensorNerve _⦋1⦌}
    (hb : b = (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ g))
    (h : b.obj ⟨⟨1⟩⟩ = N) (p : N.Pt) :
    (∃ r, SendsPoint ((CoherentNerve.underlying b).map
        (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _)) ≫
          eqToHom h) r p) ↔
      ∃ r, SendsPoint g r p := by
  subst hb
  have hg : (CoherentNerve.underlying ((CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌)
      (ComposableArrows.mk₁ g))).map
        (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _)) = g :=
    CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _
  refine exists_congr fun r => iff_of_eq (congrArg (fun g' => SendsPoint g' r p) ?_)
  exact (congrArg (fun g' => g' ≫ eqToHom h) hg).trans (Category.comp_id g)

variable {J : Set ℝ} {T : (FactorizationHomology.IntervalOp.{0} J).1 ⟶ mfldTensor B P}

/-- A map that consists of embeddings is, below, the nerve of a functor to families. -/
theorem exists_functor_of_isByEmbeddings (h : IsByEmbeddings B T) :
    ∃ G : Fam.{0} J ⥤ SnglrFam, T ≫ toFam = nerveMap G ≫ CoherentNerve.ofNerve SnglrFam := by
  obtain ⟨s, hs⟩ := h
  refine ⟨functorOfNerveMap (J := Fam.{0} J) s, ?_⟩
  rw [nerveMap_functorOfNerveMap (J := Fam.{0} J) s]
  exact hs.symm

/-- The functor of a map over pointed finite sets keeps the maps of indices. -/
theorem comp_indexFunctor_eq {G : Fam.{0} J ⥤ SnglrFam}
    (hT : T ≫ mfldTensor.proj B P = (FactorizationHomology.IntervalOp J).2)
    (hG : T ≫ toFam = nerveMap G ≫ CoherentNerve.ofNerve SnglrFam) :
    G ⋙ SnglrFam.indexFunctor = Fam.index J := by
  apply eq_of_nerveMap_eq
  refine Eq.trans ?_ hT
  exact (congrArg (fun t => nerveMap G ≫ t) ofNerve_proj.symm).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun t => t ≫ snglrTensorNerve.proj) hG.symm).trans (Category.assoc _ _ _)))

variable {M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌} {f : C(Points M, ℝ)}
  {T : (FactorizationHomology.IntervalOp.{0} (Icc (-1 : ℝ) 1)).1 ⟶ mfldTensor B P}
  {d : nerve (Disc.{0} (Icc (-1 : ℝ) 1)) ⟶ altSliceOver (SSet.yonedaEquiv.symm M)}

/-- The value of the cocone of a diagram of objects over `M` at an index is the edge to `M` that
its object is. -/
theorem app_cocone_eq_overEdge {K : SSet.{1}} {d : K ⟶ altSliceOver (SSet.yonedaEquiv.symm M)}
    (U : K _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const U) (𝟙 Δ[1]) ≫ (d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫
        (underlying (mfldTensor.proj B P)).ι) = (overEdge M (d.app _ U)).1 := by
  refine Eq.trans ?_ (congrArg Subtype.val (?_ : (altSliceOver.cocone M).app (op ⦋1⦌)
    (d.app _ (K.σ 0 U),
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = overEdge M (d.app _ U)))
  · exact component_eq_app_σ _ U
  · let z : (Δ[0] : SSet.{1}) _⦋1⦌ :=
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
    have h := congrArg (fun φ : Δ[0] ⊗ Δ[1] ⟶ (underlying (mfldTensor.proj B P) : SSet.{1}) =>
      φ.app (op ⦋1⦌) (z, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
        (altSliceOver.yonedaEquiv_symm_whiskerRight_cocone M (d.app _ U))
    refine Eq.trans ?_ h
    change (altSliceOver.cocone M).app (op ⦋1⦌) (_, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
      (altSliceOver.cocone M).app (op ⦋1⦌) ((SSet.yonedaEquiv.symm (d.app _ U)).app (op ⦋1⦌) z,
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    refine congrArg (fun x => (altSliceOver.cocone M).app (op ⦋1⦌)
      (x, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
        ((NatTrans.naturality_apply d (SimplexCategory.σ (0 : Fin 1)).op U).trans ?_)
    exact congrArg (fun e : ⦋1⦌ ⟶ ⦋0⦌ => (altSliceOver (SSet.yonedaEquiv.symm M)).map e.op
      (d.app _ U)) (Subsingleton.elim _ _)

/-- The embeddings of the cocone of a collar-gluing form a cocone of families over the values
of the algebra on single subsets. -/
theorem ι₀_eq_of_comp_ofNerve {G : Fam.{0} (Icc (-1 : ℝ) 1) ⥤ SnglrFam}
    (hG : T ≫ toFam = nerveMap G ≫ CoherentNerve.ofNerve SnglrFam)
    (hd : d ≫ altSliceOver.forget _ ≫ (underlying (mfldTensor.proj B P)).ι =
      nerveMap (Disc.single (Icc (-1 : ℝ) 1)) ≫ T)
    {s : nerve (Disc.{0} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ nerve SnglrFam}
    (hs : s ≫ CoherentNerve.ofNerve SnglrFam =
      ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι) ≫ toFam) :
    ι₀ ≫ s = nerveMap (Disc.single (Icc (-1 : ℝ) 1) ⋙ G) := by
  have e₁ : ι₀ ≫ (d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι =
      nerveMap (Disc.single (Icc (-1 : ℝ) 1)) ≫ T := by
    rw [ι₀_comp_assoc, ← Category.assoc ι₀, altSliceOver.ι₀_cocone]
    exact hd
  apply ofNerve_cancel
  refine (Category.assoc _ _ _).trans ((congrArg (fun t => ι₀ ≫ t) hs).trans ?_)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ toFam) e₁)).trans ?_
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun t => nerveMap (Disc.single (Icc (-1 : ℝ) 1)) ≫ t) hG).trans
      (Category.assoc _ _ _).symm)

/-- The cocone of embeddings of a collar-gluing ends at the family of the manifold. -/
theorem ι₁_eq_of_comp_ofNerve {s : nerve (Disc.{0} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ nerve SnglrFam}
    (hs : s ≫ CoherentNerve.ofNerve SnglrFam =
      ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι) ≫ toFam) :
    ι₁ ≫ s = SSet.const (nerveEquiv.symm (familyOf M.1)) := by
  have e₁ : ι₁ ≫ (d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι =
      SSet.const M.1 := by
    rw [ι₁_comp_assoc, ← Category.assoc ι₁, altSliceOver.ι₁_cocone, SSet.const_comp,
      SSet.comp_const]
    rfl
  apply ofNerve_cancel
  refine (Category.assoc _ _ _).trans ((congrArg (fun t => ι₁ ≫ t) hs).trans ?_)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ toFam) e₁)).trans ?_
  refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
  exact congrArg SSet.const (SnglrFam.eq_ofNerve_mk₀ (toFam.app _ M.1))

/-- The edge to `M` of an index is the edge of the leg of the cocone of embeddings. -/
theorem base_overEdge_eq {D : Type 1} [Category.{0} D]
    {d : nerve D ⟶ altSliceOver (SSet.yonedaEquiv.symm M)} {pt : SnglrFam}
    {G : D ⥤ SnglrFam}
    {leg : G ⟶ (CategoryTheory.Functor.const _).obj pt}
    (hs : nerveHomotopy leg ≫ CoherentNerve.ofNerve SnglrFam =
      ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι) ≫ toFam)
    (U : D) :
    (overEdge M (d.app _ (nerveEquiv.symm U))).1.base =
      (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ (leg.app U)) := by
  let c : Δ[1] ⟶ nerve D ⊗ Δ[1] :=
    lift (SSet.const (nerveEquiv.symm U)) (𝟙 Δ[1])
  let h : nerve D ⊗ Δ[1] ⟶ mfldTensor B P :=
    (d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι
  have h₁ : SSet.yonedaEquiv (c ≫ h) = (overEdge M (d.app _ (nerveEquiv.symm U))).1 :=
    app_cocone_eq_overEdge (d := d) (nerveEquiv.symm U)
  have h₂ : SSet.yonedaEquiv (c ≫ h ≫ toFam) = toFam.app _ (SSet.yonedaEquiv (c ≫ h)) :=
    component_comp h toFam _
  have h₃ : c ≫ h ≫ toFam = c ≫ nerveHomotopy leg ≫ CoherentNerve.ofNerve SnglrFam :=
    congrArg (fun φ => c ≫ φ) hs.symm
  have h₄ : SSet.yonedaEquiv (c ≫ nerveHomotopy leg ≫ CoherentNerve.ofNerve SnglrFam) =
      (CoherentNerve.ofNerve SnglrFam).app _ (SSet.yonedaEquiv (c ≫ nerveHomotopy leg)) :=
    component_comp (nerveHomotopy leg) (CoherentNerve.ofNerve SnglrFam) _
  refine (congrArg (fun e => toFam.app (op ⦋1⦌) e) h₁).symm.trans ?_
  refine h₂.symm.trans ((congrArg SSet.yonedaEquiv h₃).trans (h₄.trans ?_))
  exact congrArg ((CoherentNerve.ofNerve SnglrFam).app _) (component_nerveHomotopy leg U)

/-- The legs of the cocone of a collar-gluing: morphisms of families to `M`, natural in the
subset, whose images are the preimages. -/
theorem exists_legs (hd : IsCollarAlgebra M f T d) {G : Fam.{0} (Icc (-1 : ℝ) 1) ⥤ SnglrFam}
    (hG : T ≫ toFam = nerveMap G ≫ CoherentNerve.ofNerve SnglrFam) :
    ∃ L : ∀ U, G.obj ((Disc.single (Icc (-1 : ℝ) 1)).obj U) ⟶ familyOf M.1,
      (∀ (U U') (a : U ⟶ U'), G.map ((Disc.single _).map a) ≫ L U' = L U) ∧
      (∀ U i, ∃ l, SnglrFam.HomSimplex.index (L U) i = some l) ∧
      ∀ U (p : Points M), (∃ r, SendsPoint (L U) r p) ↔ f p ∈ U.down.1 := by
  obtain ⟨-, -, hd₂, hd₃, -, -, ⟨s, hs⟩⟩ := hd
  obtain ⟨⟨pt, leg⟩, hc, hpt⟩ := exists_nerveCocone_eq (J := Disc.{0} (Icc (-1 : ℝ) 1)) s _
    (ι₀_eq_of_comp_ofNerve hG hd₂ hs) (ι₁_eq_of_comp_ofNerve hs)
  obtain rfl : pt = familyOf M.1 := nerveEquiv.symm.injective hpt
  have hedge := base_overEdge_eq (M := M) (d := d) (leg := leg)
    ((congrArg (fun t => t ≫ CoherentNerve.ofNerve SnglrFam) hc).trans hs)
  refine ⟨fun U => leg.app U, fun U U' a => (leg.naturality a).trans (Category.comp_id _),
    fun U i => ?_, fun U p => ?_⟩
  · have hmem : SnglrFam.IsOverPt 1 (overEdge M (d.app _ (nerveEquiv.symm U))).1.base :=
      SnglrFam.isOverPt_of_mem (overEdge M (d.app _ (nerveEquiv.symm U))).2
    rw [hedge U] at hmem
    have h := hmem.index ⟨(0 : Fin 2)⟩ ⟨1⟩ (op ⦋0⦌)
      (CoherentNerve.Chains.edge (ULift.up (0 : Fin 2)) (ULift.up 1) (ULift.up_le.2 (Fin.zero_le _))
        (op ⦋0⦌)) i
    exact ⟨_, h⟩
  · refine Iff.trans ?_ (Set.ext_iff.1 (hd₃ (nerveEquiv.symm U)) p)
    refine (exists_sendsPoint_edge_iff (leg.app U) (hedge U)
      (familyOf_target M (d.app _ (nerveEquiv.symm U))) p).symm.trans ?_
    exact SnglrFam.exists_sendsPoint_iff _ p

variable {V : SSet.{1}} {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q] {F : mfldTensor B P ⟶ V}
  [IsManifoldProperty P] [Quasicategory snglrNerve]
  [∀ X Y : SnglrFam, KanComplex (SimplicialCategory.sHom X Y)]

/-- The algebra of a collar-gluing followed by a symmetric monoidal functor is an algebra on
`[-1, 1]`, if the inclusions that are isotopy equivalences go to invertible edges: it sends
disjoint unions to exhaustive morphisms, whose edges are coCartesian. -/
theorem isAlgebra_collarAlgebra_comp
    (hF : IsSymMonFunctor (mfldTensor.proj B P) q F) (hd : IsCollarAlgebra M f T d)
    (hconst : ∀ (U U' : Set ℝ)
      (h : FactorizationHomology.IntervalOp.IsIsotopyEquivalence (Icc (-1 : ℝ) 1) U U'),
      IsInvertibleEdge ((FactorizationHomology.IntervalOp.inclEdge.{0} h.isDiscLike_left
        h.isDiscLike_right h.subset).map T)) :
    FactorizationHomology.IntervalOp.IsAlgebra (Icc (-1 : ℝ) 1) q (T ≫ F) :=
  ⟨inferInstance, ⟨by rw [Category.assoc, hF.1, hd.2.1],
    fun e he => hF.2 _ (isCoCartesianEdge_of_isExhaustive _ (hd.2.2.2.2.2.1 e he))⟩,
    fun U U' h => isInvertibleEdge_of_edge_eq rfl ((hconst U U' h).map F)⟩

/-- Read on the line by an increasing bijection with `(-1, 1)`, the algebra of a collar-gluing
followed by a symmetric monoidal functor is an `E₁`-algebra over which that algebra is a pair of
modules. -/
theorem isModulePair_collarAlgebra_comp
    (hF : IsSymMonFunctor (mfldTensor.proj B P) q F) (hd : IsCollarAlgebra M f T d)
    (hconst : ∀ (U U' : Set ℝ)
      (h : FactorizationHomology.IntervalOp.IsIsotopyEquivalence (Icc (-1 : ℝ) 1) U U'),
      IsInvertibleEdge ((FactorizationHomology.IntervalOp.inclEdge.{0} h.isDiscLike_left
        h.isDiscLike_right h.subset).map T)) (φ : ℝ ≃o Ioo (-1 : ℝ) 1) :
    FactorizationHomology.IsModulePair q
      (FactorizationHomology.IntervalOp.reparam φ ≫ T ≫ F) (T ≫ F) :=
  (isAlgebra_collarAlgebra_comp hF hd hconst).isModulePair_reparam_comp φ

end BManifold

end
