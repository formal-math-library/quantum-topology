import Canon.AlgebraicGeometry.IndCoh.Basic

namespace AlgebraicGeometry

universe w w' u' v u

open CategoryTheory Limits Simplicial MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  Opposite

/-- A vertex lies in a full sub-simplicial set iff it satisfies the predicate. -/
private lemma mem_fullSubcomplex_zero {Y : SSet.{u}} {P : Y _⦋0⦌ → Prop} {v : Y _⦋0⦌} :
    v ∈ (Y.fullSubcomplex P).obj (op ⦋0⦌) ↔ P v := by
  constructor
  · intro h
    have h' : ∀ f : ⦋0⦌ ⟶ ⦋0⦌, P (Y.map f.op v) := h
    simpa only [op_id, CategoryTheory.Functor.map_id, types_id_apply] using h' (𝟙 _)
  · intro h
    have h' : ∀ f : ⦋0⦌ ⟶ ⦋0⦌, P (Y.map f.op v) := fun f ↦ by
      rw [Subsingleton.elim f (𝟙 _)]
      simpa only [op_id, CategoryTheory.Functor.map_id, types_id_apply] using h
    exact h'

namespace SheafCategories

variable {C : Type u} [Category.{v} C] {V : SSet.{u'}} {μ : V.MonoidalData}
  {S : SheafCategories.{w'} C V μ} (ss : S.SingularSupport) {X : Cᵒᵖ}

/-- `QC^!_{Sing(X)}(X) = QC^!(X)`: no constraint on singular support is no constraint. -/
theorem SingularSupport.indCohWithSupport_univ : ss.indCohWithSupport (X := X) Set.univ = ⊤ :=
  eq_top_iff.2 fun _ _ _ _ => Set.subset_univ _

/-- `QC^!_∅(X)` consists exactly of the zero objects. -/
theorem SingularSupport.mem_indCohWithSupport_empty_iff (F : (S.indCoh X).carrier _⦋0⦌) :
    F ∈ (ss.indCohWithSupport ∅).obj (op ⦋0⦌) ↔ SSet.IsZeroObject (S.indCoh X).carrier F :=
  mem_fullSubcomplex_zero.trans (Set.subset_empty_iff.trans (ss.singSupp_eq_empty_iff F))

/-- `QC(X)` sits inside `QC^!_Λ(X)` through `Ξ` as soon as `Λ` contains the zero section. -/
theorem SingularSupport.xi_mem_indCohWithSupport {Λ : Set (ss.sing X)}
    (hΛ : ss.zeroSection X ⊆ Λ) (F : (S.qc X).carrier _⦋0⦌) :
    (S.xi X).app _ F ∈ (ss.indCohWithSupport Λ).obj (op ⦋0⦌) :=
  mem_fullSubcomplex_zero.2 ((ss.singSupp_xi_subset F).trans hΛ)

/-- Conversely, every object of `QC^!_{zero section}(X)` is, up to equivalence, `Ξ G` for some
`G ∈ QC(X)`: `QC^!_{zero section}(X) = Ξ(QC(X))`. -/
theorem SingularSupport.exists_xi_of_mem_indCohWithSupport_zeroSection
    {F : (S.indCoh X).carrier _⦋0⦌}
    (hF : F ∈ (ss.indCohWithSupport (ss.zeroSection X)).obj (op ⦋0⦌)) :
    ∃ G : (S.qc X).carrier _⦋0⦌,
      Nonempty (SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj _)
        ((S.xi X).app _ G) ≅ SSet.Truncated.HomotopyCategory.mk F) :=
  ss.exists_xi_of_singSupp_subset F (mem_fullSubcomplex_zero.1 hF)

/-- The essential image of `Ξ` lies in `QC^!_Λ(X)` as soon as `Λ` contains the zero section: an
object equivalent to some `Ξ G` has singular support in the zero section. With
`exists_xi_of_mem_indCohWithSupport_zeroSection`, `QC^!_{zero section}(X)` is exactly the
essential image of `Ξ`. -/
theorem SingularSupport.xi_mem_indCohWithSupport_of_iso {Λ : Set (ss.sing X)}
    (hΛ : ss.zeroSection X ⊆ Λ) {F : (S.indCoh X).carrier _⦋0⦌}
    (hF : ∃ G : (S.qc X).carrier _⦋0⦌,
      Nonempty (SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj _)
        ((S.xi X).app _ G) ≅ SSet.Truncated.HomotopyCategory.mk F)) :
    F ∈ (ss.indCohWithSupport Λ).obj (op ⦋0⦌) := by
  obtain ⟨G, ⟨e⟩⟩ := hF
  exact mem_fullSubcomplex_zero.2
    ((ss.singSupp_congr e).symm.subset.trans ((ss.singSupp_xi_subset G).trans hΛ))

/-- `g^!` carries `QC^!_Λ(X)` into `QC^!_{Λ'}(Y)` for every closed `Λ'` that contains the
codirections of `Λ` pulled back to `Y`, for an arrow `g : X ⟶ Y` of `Cᵒᵖ`. -/
theorem SingularSupport.shriek_mem_indCohWithSupport {Y : Cᵒᵖ} (g : X ⟶ Y)
    {Λ : SubMulAction ss.spaces.k (ss.sing X)} {Λ' : Set (ss.sing Y)} (hΛ' : IsClosed Λ')
    (h : (ComplementaryLemmas.SingularitySpaces.pullback g.unop Λ : Set (ss.sing Y)) ⊆ Λ')
    {F : (S.indCoh X).carrier _⦋0⦌} (hF : F ∈ (ss.indCohWithSupport Λ).obj (op ⦋0⦌)) :
    (S.shriek g).app _ F ∈ (ss.indCohWithSupport Λ').obj (op ⦋0⦌) :=
  mem_fullSubcomplex_zero.2 <| (ss.supp_shriek_subset g F).trans <| closure_minimal
    (Set.Subset.trans (ComplementaryLemmas.SingularitySpaces.pullback_mono g.unop
      (mem_fullSubcomplex_zero.1 hF)) h) hΛ'

include ss in
/-- `g^!` carries quasi-coherent objects to quasi-coherent ones: codirections that are zero pull
back to zero. -/
theorem SingularSupport.exists_xi_shriek_xi {Y : Cᵒᵖ} (g : X ⟶ Y) (G : (S.qc X).carrier _⦋0⦌) :
    ∃ G' : (S.qc Y).carrier _⦋0⦌,
      Nonempty (SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj _)
        ((S.xi Y).app _ G') ≅
          SSet.Truncated.HomotopyCategory.mk ((S.shriek g).app _ ((S.xi X).app _ G))) := by
  refine ss.exists_xi_of_mem_indCohWithSupport_zeroSection <| ss.shriek_mem_indCohWithSupport g
    (Λ := ss.spaces.zeroSection X.unop) (ss.spaces.isClosed_zeroSection Y.unop) ?_
    (ss.xi_mem_indCohWithSupport subset_rfl G)
  rintro p ⟨q, hq, h, e⟩
  exact e.symm.trans ((congrArg _ hq).trans (map_zero _))

/-- The singular support of an object that is not zero meets the zero section. -/
theorem SingularSupport.nonempty_singSupp_inter_zeroSection {F : (S.indCoh X).carrier _⦋0⦌}
    (hF : ¬ SSet.IsZeroObject (S.indCoh X).carrier F) :
    (ss.singSupp F ∩ ss.zeroSection X).Nonempty := by
  obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.2 (mt (ss.singSupp_eq_empty_iff F).1 hF)
  exact ⟨(0 : ss.spaces.k) • p, ((ss.support X).supp F).smul_mem 0 hp, zero_smul ss.spaces.k p.2⟩

/-- `Ξ(Perf(X)) ⊆ Coh_Λ(X)` as soon as `Λ` contains the zero section. -/
theorem SingularSupport.xi_mem_cohWithSupport {Λ : Set (ss.sing X)} (hΛ : ss.zeroSection X ⊆ Λ)
    {F : (S.qc X).carrier _⦋0⦌} (hF : S.isPerf F) :
    (S.xi X).app _ F ∈ (ss.cohWithSupport Λ).obj (op ⦋0⦌) :=
  mem_fullSubcomplex_zero.2 ⟨S.isCoh_xi hF, (ss.singSupp_xi_subset F).trans hΛ⟩

/-- An object of `Coh_Λ(X)` is coherent and lies in `QC^!_Λ(X)`. -/
theorem SingularSupport.isCoh_of_mem_cohWithSupport {Λ : Set (ss.sing X)}
    {F : (S.indCoh X).carrier _⦋0⦌} (hF : F ∈ (ss.cohWithSupport Λ).obj (op ⦋0⦌)) :
    S.isCoh F ∧ F ∈ (ss.indCohWithSupport Λ).obj (op ⦋0⦌) :=
  ⟨(mem_fullSubcomplex_zero.1 hF).1, mem_fullSubcomplex_zero.2 (mem_fullSubcomplex_zero.1 hF).2⟩

/-- An object of `Coh_Λ(X)` is a compact object of `QC^!(X)`. -/
theorem SingularSupport.isCompactObject_of_mem_cohWithSupport {Λ : Set (ss.sing X)}
    {F : (S.indCoh X).carrier _⦋0⦌} (hF : F ∈ (ss.cohWithSupport Λ).obj (op ⦋0⦌)) :
    SSet.IsCompactObject.{w'} F :=
  (S.isCoh_iff F).1 (ss.isCoh_of_mem_cohWithSupport hF).1

/-- `Ξ_X : QC(X) → QC^!(X)` is a left adjoint. -/
theorem isLeftAdjointMap_xi (S : SheafCategories.{w'} C V μ) (X : Cᵒᵖ) :
    SSet.IsLeftAdjointMap (S.xi X) :=
  ⟨_, _, .mk (S.adj X)⟩

end SheafCategories

/-- The vertices of `Map(K, Y)` are the maps `K → Y`. -/
noncomputable def ihomVertexEquiv (K Y : SSet.{w}) : ((ihom K).obj Y) _⦋0⦌ ≃ (K ⟶ Y) :=
  SSet.yonedaEquiv.symm.trans <| ((ihom.adjunction K).homEquiv Δ[0] Y).symm.trans <|
    (whiskerLeftIso K (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit) ≪≫
      ρ_ K).homCongr (Iso.refl Y)

variable {C : Type u} [Category.{v} C]

/-- The `T`-points of `X^K` are the maps `K → X(T)`: `X^K` is the cotensor, not the tensor. -/
noncomputable def mappingStack_vertexEquiv (K : SSet.{w}) (X : Cᵒᵖ ⥤ SSet.{w}) (T : Cᵒᵖ) :
    ((mappingStack K X).obj T) _⦋0⦌ ≃ (K ⟶ X.obj T) :=
  ihomVertexEquiv K (X.obj T)

/-- `X^∅` is the point: it has exactly one `T`-point. -/
theorem mappingStack_initial_unique (X : Cᵒᵖ ⥤ SSet.{w}) (T : Cᵒᵖ) :
    Nonempty (Unique (((mappingStack (⊥_ SSet.{w}) X).obj T) _⦋0⦌)) :=
  ⟨(mappingStack_vertexEquiv _ X T).unique⟩

/-- The circle is Mathlib's simplicial circle `SSet.S1` in universe `0`. -/
theorem circle_eq_S1 : SSet.circle.{0} = SSet.S1 := rfl

/-- Arrows of the one-object groupoid of `G` are the elements of `G`. -/
def arrowSingleObjEquiv (G : Type w) [Group G] : Arrow (SingleObj G) ≃ G where
  toFun a := a.hom
  invFun g := Arrow.mk (show SingleObj.star G ⟶ SingleObj.star G from g)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `L(BG) ≃ G/G`, on points: the `T`-points of the loop space of `BG` (the constant
prestack at the nerve of `G`) are the elements of `G`, the objects of the adjoint quotient. -/
noncomputable def loopStack_classifying_vertexEquiv (G : Type w) [Group G] (T : Cᵒᵖ) :
    ((loopStack ((Functor.const Cᵒᵖ).obj (nerve (SingleObj G)))).obj T) _⦋0⦌ ≃ G :=
  (ihomVertexEquiv _ _).trans <|
    (Cofork.IsColimit.homIso (colimit.isColimit (parallelPair
      (SSet.stdSimplex.δ 0 : (Δ[0] : SSet.{w}) ⟶ Δ[1]) (SSet.stdSimplex.δ 1))) _).trans <|
    (Equiv.subtypeUnivEquiv fun _ =>
      SSet.yonedaEquiv.injective (by apply ComposableArrows.ext₀; rfl)).trans <|
    SSet.yonedaEquiv.trans <| ComposableArrows.arrowEquiv.trans (arrowSingleObjEquiv G)

end AlgebraicGeometry
