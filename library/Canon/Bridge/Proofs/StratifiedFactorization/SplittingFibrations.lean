/-
Splittings over their sources and over their targets with the discarded members.
-/
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.Topology.Conical.ExhaustiveCoCartesian
import Canon.Lemmas.Topology.Conical.FamilySegal
import Canon.Lemmas.Topology.Conical.FamilyVertices
import Canon.Lemmas.Topology.Conical.Splitting.Factors
import Canon.Lemmas.Topology.Conical.Splitting.Pieces
import Canon.Other.Proofs.HigherCategory.Quasicategory.Sifted

/-!
# Splittings over their sources and over their targets

In the nerve of splittings along a map of pointed index sets the sources are families over a
pointed set, and so are the targets and each discarded member.  A splitting follows a morphism
over identities into its source, and morphisms into its targets and its discarded members, so
the two projections to these fibres are right fibrations.

## Main definitions and results

* `Topology.SnglrFam.Splitting.srcMap`, `Topology.SnglrFam.Splitting.outMap`
* `Topology.SnglrFam.Splitting.srcMap_comp_memberFunctor`
* `Topology.SnglrFam.Splitting.isRightFibration_srcMap`
* `Topology.SnglrFam.Splitting.isRightFibration_pi_lift_outMap`
-/

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Set MonoidalCategory InfinityCat
  Limits

noncomputable section

namespace Topology.SnglrFam

/-- A right lifting against `Λ[1, 1]` is an edge lift at its end. -/
theorem exists_lift_horn_one {E T : SSet.{1}} {q : E ⟶ T} {σ₀ : (Λ[1, 1] : SSet.{1}) ⟶ E}
    {τ : Δ[1] ⟶ T} (h : σ₀ ≫ q = Λ[1, 1].ι ≫ τ)
    (hlift : ∀ v : E _⦋0⦌, T.δ 0 (SSet.yonedaEquiv τ) = q.app _ v →
      ∃ e : E _⦋1⦌, E.δ 0 e = v ∧ q.app _ e = SSet.yonedaEquiv τ) :
    ∃ σ : Δ[1] ⟶ E, Λ[1, 1].ι ≫ σ = σ₀ ∧ σ ≫ q = τ := by
  have hend : ∀ {Z : SSet.{1}} (φ : Δ[1] ⟶ Z),
      φ.app _ (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = Z.δ 0 (SSet.yonedaEquiv φ) := fun φ =>
    Eq.symm ((SSet.yonedaEquiv_naturality (SimplexCategory.δ (0 : Fin 2)) φ).trans
      ((SSet.yonedaEquiv_comp _ φ).trans (congrArg (φ.app _) (stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)))))))
  obtain ⟨e, he₀, he⟩ := hlift (σ₀.app _ hornOneVertex) ((hend τ).symm.trans
    (ConcreteCategory.congr_hom (congr_app h.symm _) hornOneVertex))
  refine ⟨SSet.yonedaEquiv.symm e, horn_one_one_hom_ext ?_,
    SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ q).trans
      ((congrArg _ (Equiv.apply_symm_apply _ _)).trans he))⟩
  refine Eq.trans ?_ he₀
  exact (hend (SSet.yonedaEquiv.symm e)).trans (by rw [Equiv.apply_symm_apply])

/-- The simplices of morphisms of a simplex over `⟨m⟩` lie over the identity. -/
theorem IsOverPt.isDiag {m : ℕ} {J : Type} [LinearOrder J]
    {σ : EnrichedFunctor SSet.{0} (SimplicialThickening J) SnglrFam} (h : IsOverPt m σ) (a b : J)
    {d : SimplexCategoryᵒᵖ} (v : (CoherentNerve.Chains a b).obj d) :
    IsDiag ((σ.map ⟨a⟩ ⟨b⟩).app d v) :=
  ⟨(h.card a).trans (h.card b).symm, h.index a b d v⟩

/-- An edge over `⟨m⟩` is given by a morphism over the identity into its end. -/
theorem exists_diag_hom {m : ℕ} (T : snglrTensorNerve _⦋1⦌) (h : IsOverPt m T) {Y : SnglrFam}
    (hY : snglrTensorNerve.δ 0 T = famVertex Y) :
    ∃ (M : Fin m → SnglrInfty) (g : ofFn M ⟶ Y), IsDiag (d := op ⦋0⦌) g ∧
        T = (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ g) := by
  obtain rfl : T.obj ⟨⟨1⟩⟩ = Y :=
    congrArg (fun S : snglrTensorNerve _⦋0⦌ => EnrichedFunctor.obj S ⟨⟨0⟩⟩) hY
  let p := CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _)
  let g := (CoherentNerve.underlying T).map p
  have hg : IsDiag (d := op ⦋0⦌) g := by
    have e : g = (homEquiv' _ _).symm ((T.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) (homEquiv' _ _ p)) :=
      CoherentNerve.underlying_map _ _
    obtain ⟨hc, hi⟩ := h.isDiag (σ := T) ⟨0⟩ ⟨1⟩ (d := op ⦋0⦌) (homEquiv' _ _ p)
    exact ⟨hc, fun i => (congrArg (fun f => HomSimplex.index f i) e).trans (hi i)⟩
  obtain ⟨X, g', hX, hg', hT⟩ : ∃ (X : SnglrFam) (g' : X ⟶ T.obj ⟨⟨1⟩⟩), X.card = m ∧
      IsDiag (d := op ⦋0⦌) g' ∧
        T = (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ g') :=
    ⟨_, g, h.card ⟨0⟩, hg, CoherentNerve.eq_ofOrderFunctor_mk₁ T⟩
  obtain ⟨k, M⟩ := X
  obtain rfl : k = m := hX
  exact ⟨M, g', hg', hT⟩

namespace Splitting

variable {n l : ℕ} {α : Fin n → Option (Fin l)}

theorem isOverPt_srcFunctor {d : SimplexCategoryᵒᵖ}
    (σ : (SimplicialNerve (Splitting α)).obj d) :
    IsOverPt n ((CoherentNerve.mapOfEnriched (srcFunctor α)).app d σ) :=
  ⟨fun _ => rfl, fun a b e v i =>
    (congrFun ((σ.map ⟨a⟩ ⟨b⟩).app e v).2.1 i).trans (congrArg some (Fin.ext rfl))⟩

theorem isOverPt_tgtFunctor {d : SimplexCategoryᵒᵖ}
    (σ : (SimplicialNerve (Splitting α)).obj d) :
    IsOverPt l ((CoherentNerve.mapOfEnriched (tgtFunctor α)).app d σ) :=
  ⟨fun _ => rfl, fun a b e v i =>
    (congrFun ((σ.map ⟨a⟩ ⟨b⟩).app e v).2.2.1 i).trans (congrArg some (Fin.ext rfl))⟩

theorem isOverPt_partFunctor (i : Fin n) {d : SimplexCategoryᵒᵖ}
    (σ : (SimplicialNerve (Splitting α)).obj d) :
    IsOverPt 1 ((CoherentNerve.mapOfEnriched (partFunctor α i)).app d σ) :=
  ⟨fun _ => rfl, fun _ _ _ _ _ => congrArg some (Fin.ext rfl)⟩

variable (α) in
/-- The sources of splittings, as families over `⟨n⟩`. -/
def srcMap : SimplicialNerve (Splitting α) ⟶
    (fibre snglrTensorNerve.proj (NFin.pt.{1} n) : SSet.{1}) :=
  Subcomplex.lift (CoherentNerve.mapOfEnriched (srcFunctor α)) (by
    rintro d - ⟨σ, rfl⟩
    exact mem_of_isOverPt (isOverPt_srcFunctor σ))

/-- The member of the sources of index `i` is the one-member functor at `i`. -/
theorem memberSimplex_srcFunctor (i : Fin n) {d : SimplexCategoryᵒᵖ}
    (σ : (SimplicialNerve (Splitting α)).obj d) :
    memberSimplex (isOverPt_srcFunctor σ) i =
      (CoherentNerve.mapOfEnriched (partFunctor α i)).app d σ := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun a b => (Category.comp_id _).trans ?_
  ext e v
  let w := ((σ.map a b).app e v).1.1
  have hw : ∀ k, HomSimplex.index w k = some k := congrFun ((σ.map a b).app e v).2.1
  let s := σ.obj a
  let s' := σ.obj b
  change CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl s.srcFam i) e)
      (CoherentNerve.sComp w (CoherentNerve.constSimplex (memberHom s'.srcFam i) e)) =
    diagSimplex (M := fun _ : Fin 1 => s.src i) (N := fun _ : Fin 1 => s'.src i)
      fun _ => diagMap w (funext hw) i
  rw [constSimplex_memberIncl, constSimplex_memberHom]
  have hk : HomSimplex.index (CoherentNerve.sComp w (memberHomAt s'.srcFam i e)) i =
      some (0 : Fin 1) :=
    (index_sComp w (memberHomAt s'.srcFam i e) i).trans
      ((congrArg (fun o => Option.bind o _) (hw i)).trans (memberIndex_self s'.srcFam i))
  have hidx : HomSimplex.index (CoherentNerve.sComp (memberInclAt s.srcFam i e)
      (CoherentNerve.sComp w (memberHomAt s'.srcFam i e))) = some := funext fun j =>
    (index_sComp (memberInclAt s.srcFam i e) _ j).trans
      (hk.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _)))
  refine diag_ext (M := fun _ : Fin 1 => s.src i) (N := fun _ : Fin 1 => s'.src i) hidx rfl
    fun j z => ?_
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
  refine (map_sComp_apply (memberInclAt s.srcFam i e) _ (congrFun hidx (0 : Fin 1)) rfl hk z).trans
    ?_
  exact map_sComp_apply w (memberHomAt s'.srcFam i e) hk (hw i) (memberIndex_self s'.srcFam i) _

variable (α) in
/-- A member of the sources, as a family over `⟨1⟩`. -/
def partMap (i : Fin n) : SimplicialNerve (Splitting α) ⟶
    (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}) :=
  Subcomplex.lift (CoherentNerve.mapOfEnriched (partFunctor α i)) (by
    rintro d - ⟨σ, rfl⟩
    exact mem_of_isOverPt (isOverPt_partFunctor i σ))

/-- The members of the sources are the members of the families of sources. -/
theorem srcMap_comp_memberFunctor (i : Fin n) :
    srcMap α ≫ SnglrFam.memberFunctor n i = partMap α i :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun σ =>
    Subtype.ext (memberSimplex_srcFunctor i σ)

/-- The projection to the sources is a right fibration. -/
theorem isRightFibration_srcMap : SSet.IsRightFibration_o (srcMap α) := by
  intro m k hk
  refine ⟨fun {σ₀ τ} sq => ?_⟩
  let τ' := τ ≫ (fibre snglrTensorNerve.proj (NFin.pt.{1} n)).ι
  have w : σ₀ ≫ CoherentNerve.mapOfEnriched (srcFunctor α) = Λ[m + 1, k].ι ≫ τ' :=
    congrArg (· ≫ (fibre snglrTensorNerve.proj (NFin.pt.{1} n)).ι) sq.w
  have hτ : IsOverPt n (SSet.yonedaEquiv τ' :
      EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (m + 2)))) SnglrFam) :=
    isOverPt_of_mem (SSet.yonedaEquiv τ).2
  suffices ∃ σ, Λ[m + 1, k].ι ≫ σ = σ₀ ∧
      σ ≫ CoherentNerve.mapOfEnriched (srcFunctor α) = τ' by
    obtain ⟨σ, h₁, h₂⟩ := this
    exact ⟨⟨⟨σ, h₁, (cancel_mono (fibre snglrTensorNerve.proj (NFin.pt.{1} n)).ι).1 h₂⟩⟩⟩
  obtain _ | m := m
  · obtain rfl : k = 1 := by
      fin_cases k
      · exact absurd hk (by decide)
      · rfl
    refine exists_lift_horn_one w fun v hv => ?_
    obtain ⟨M, g, hg, hT⟩ := exists_diag_hom _ hτ (Y := (v.obj ⟨⟨0⟩⟩).srcFam)
      (hv.trans (eq_ofNerve_mk₀ _))
    obtain ⟨e, he₀, he⟩ := exists_edge_lift_src hasCopairs hasFactors _ g hg
    exact ⟨e, he₀.trans (eq_ofNerve_mk₀ v).symm, he.trans hT.symm⟩
  · exact exists_horn_fill_src hasCopairs hasFactors hk σ₀ τ' w
      fun i j d s => hτ.isDiag i j s

section Out

variable {α : Fin n → Option (Fin 1)}

variable (α) in
/-- The target of a splitting onto one index and its discarded members, as families over
`⟨1⟩`. -/
def outMap (a : Option {i : Fin n // α i = none}) : SimplicialNerve (Splitting α) ⟶
    (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}) :=
  Subcomplex.lift (CoherentNerve.mapOfEnriched (outFunctor α a)) (by
    rintro d - ⟨σ, rfl⟩
    rcases a with _ | i
    · exact mem_of_isOverPt (isOverPt_tgtFunctor σ)
    · exact mem_of_isOverPt (isOverPt_partFunctor i.1 σ))

theorem outMap_some (i : {i : Fin n // α i = none}) :
    outMap α (some i) = srcMap α ≫ SnglrFam.memberFunctor n i.1 :=
  (srcMap_comp_memberFunctor i.1).symm

/-- The projection to the targets and the discarded members is a right fibration. -/
theorem isRightFibration_pi_lift_outMap :
    SSet.IsRightFibration_o (Pi.lift (outMap α)) := by
  intro m k hk
  refine ⟨fun {σ₀ τ} sq => ?_⟩
  let τ' := fun a => τ ≫ Pi.π _ a ≫ (fibre snglrTensorNerve.proj (NFin.pt.{1} 1)).ι
  have w : ∀ a, σ₀ ≫ CoherentNerve.mapOfEnriched (outFunctor α a) = Λ[m + 1, k].ι ≫ τ' a :=
    fun a => by
      rw [← Category.assoc, ← sq.w, Category.assoc, Pi.lift_π_assoc]
      rfl
  have hτ : ∀ a, IsOverPt 1 (SSet.yonedaEquiv (τ' a) :
      EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (m + 2)))) SnglrFam) :=
    fun a => isOverPt_of_mem (SSet.yonedaEquiv (τ ≫ Pi.π
      (fun _ => (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1})) a)).2
  suffices ∃ σ, Λ[m + 1, k].ι ≫ σ = σ₀ ∧
      ∀ a, σ ≫ CoherentNerve.mapOfEnriched (outFunctor α a) = τ' a by
    obtain ⟨σ, h₁, h₂⟩ := this
    refine ⟨⟨⟨σ, h₁, Pi.hom_ext _ _ fun a => ?_⟩⟩⟩
    refine (cancel_mono (fibre snglrTensorNerve.proj (NFin.pt.{1} 1)).ι).1 ?_
    rw [Category.assoc, Category.assoc, Pi.lift_π_assoc]
    exact (h₂ a).trans (Category.assoc _ _ _).symm
  obtain _ | m := m
  · obtain rfl : k = 1 := by
      fin_cases k
      · exact absurd hk (by decide)
      · rfl
    let s := (σ₀.app _ hornOneVertex).obj ⟨⟨0⟩⟩
    have hv : ∀ a, snglrTensorNerve.δ 0 (SSet.yonedaEquiv (τ' a)) =
        famVertex ((outFunctor α a).obj s) := fun a => by
      refine Eq.trans ?_ (eq_ofNerve_mk₀
        ((CoherentNerve.mapOfEnriched (outFunctor α a)).app _ (σ₀.app _ hornOneVertex)))
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app (w a).symm _) hornOneVertex)
      exact (SSet.yonedaEquiv_naturality (SimplexCategory.δ (0 : Fin 2)) (τ' a)).trans
        ((SSet.yonedaEquiv_comp _ (τ' a)).trans (congrArg ((τ' a).app _)
          (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
            (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))))))
    obtain ⟨M, g, hg, hT⟩ := exists_diag_hom _ (hτ none) (hv none)
    have hpart : ∀ i : {i : Fin n // α i = none},
        ∃ (N : SnglrInfty) (f : ofFn (fun _ : Fin 1 => N) ⟶ (partFunctor α i.1).obj s),
          IsDiag (d := op ⦋0⦌) f ∧ SSet.yonedaEquiv (τ' (some i)) =
            (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ f) := fun i => by
      obtain ⟨N, f, hf, hT⟩ := exists_diag_hom _ (hτ (some i)) (hv (some i))
      obtain ⟨N, rfl⟩ : ∃ N₀, N = fun _ => N₀ :=
        ⟨N 0, funext fun j => congrArg N (Subsingleton.elim _ _)⟩
      exact ⟨N, f, hf, hT⟩
    choose N f hf hT' using hpart
    obtain ⟨e, he₀, he, he'⟩ := exists_edge_lift_tgt hasFactors s g hg N f hf
    refine ⟨SSet.yonedaEquiv.symm e, horn_one_one_hom_ext ?_, fun a => ?_⟩
    · refine Eq.trans ?_ (he₀.trans (eq_ofNerve_mk₀ _).symm)
      exact congrArg ((SimplicialNerve (Splitting α)).map · e) (Quiver.Hom.unop_inj
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))))
    · refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
      rw [Equiv.apply_symm_apply]
      rcases a with _ | i
      · exact he.trans hT.symm
      · exact (he' i).trans (hT' i).symm
  · exact exists_horn_fill_tgt hasFactors hk σ₀ τ' w fun a i j d s => (hτ a).isDiag i j s

end Out

end Splitting

end Topology.SnglrFam
