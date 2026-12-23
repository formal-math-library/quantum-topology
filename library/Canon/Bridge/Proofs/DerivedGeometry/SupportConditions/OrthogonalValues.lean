import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.AtlasMembership
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.OrthogonalBaseChange
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.ZeroByCharts
import Canon.Lemmas.InfinityCat.CoCartesianSectionsConservative

/-!
# Sections orthogonal to the values of the supported sheaves

Let `F` be a coCartesian section of a fibrewise Ind-completion of the supported coherent modules.
Orthogonality of the value of a sheaf to the value of `F` is carried along the edges of the affines
smooth over the prestack.  So if the values at an affine `y₀` of all supported sheaves are
orthogonal to `F`, the charts out of `y₀` cover it and every supported module on a chart is built
from values of supported sheaves by cofibres and retracts, then `F` is zero.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Proposition 9.2.6.

## Main results

* `DerivedGeometry.Prestack.IsOrthogonalModule.of_sectionValue`: values along edges.
* `DerivedGeometry.Prestack.isZeroVertex_of_orthogonal_values`: vanishing of the section.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

noncomputable section

namespace InfinityCat

/-- The values of a coCartesian section at the ends of an edge of the base are joined by a
coCartesian edge over it. -/
theorem exists_isCoCartesianEdge_eval {K X : SSet.{u}} {q : X ⟶ K}
    (F : (coCartesianSections q (fst K Δ[0]) : SSet.{u}) _⦋0⦌) {a b : K _⦋0⦌} (f : Edge a b) :
    ∃ e : Edge ((coCartesianSectionsEval q (fst K Δ[0]) a).app _ F)
        ((coCartesianSectionsEval q (fst K Δ[0]) b).app _ F),
      q.app _ e.edge = f.edge ∧ IsCoCartesianEdge q e.edge := by
  let Γ : SSet.{u} := coCartesianSections q (fst K Δ[0])
  let w : K ⊗ Γ ⟶ X := MonoidalClosed.uncurry ((coCartesianSections q (fst K Δ[0])).ι ≫ fst _ _)
  have hval : ∀ c : K _⦋0⦌,
      (coCartesianSectionsEval q (fst K Δ[0]) c).app _ F = w.app _ (c, F) := fun c =>
    congrArg (w.app _) (Prod.ext (const_app_vertex c F) rfl)
  have hδ : ∀ (j : Fin 2), Γ.δ j (Γ.σ 0 F) = F := fun j => by
    fin_cases j
    · exact δ_comp_σ_self_apply (i := (0 : Fin 1)) F
    · exact δ_comp_σ_succ_apply (i := (0 : Fin 1)) F
  refine ⟨Edge.mk (w.app _ (f.edge, Γ.σ 0 F)) ?_ ?_, ?_,
    isCoCartesianEdge_uncurry_coCartesianSections_ι f.edge F⟩
  · refine (SSet.δ_naturality_apply w 1
      ((f.edge, Γ.σ 0 F) : (K ⊗ Γ : SSet.{u}) _⦋1⦌)).symm.trans (Eq.trans ?_ (hval a).symm)
    exact congrArg (w.app _) (Prod.ext f.src_eq (hδ 1))
  · refine (SSet.δ_naturality_apply w 0
      ((f.edge, Γ.σ 0 F) : (K ⊗ Γ : SSet.{u}) _⦋1⦌)).symm.trans (Eq.trans ?_ (hval b).symm)
    exact congrArg (w.app _) (Prod.ext f.tgt_eq (hδ 0))
  · have h : w ≫ q = K ◁ coCartesianSectionsProj q (fst K Δ[0]) ≫ fst K Δ[0] :=
      (MonoidalClosed.uncurry_natural_right _ _).symm.trans ((congrArg MonoidalClosed.uncurry
        ((Category.assoc _ _ _).trans (coCartesianSectionsFamily_comp q (fst K Δ[0])))).trans
        ((MonoidalClosed.uncurry_natural_left _ _).trans
          (congrArg _ (MonoidalClosed.uncurry_curry _))))
    exact congrArg (fun g : K ⊗ Γ ⟶ K =>
      g.app (op ⦋1⦌) ((f.edge, Γ.σ 0 F) : (K ⊗ Γ : SSet.{u}) _⦋1⦌)) h

end InfinityCat

namespace DerivedGeometry.Prestack

open DGModule (homClass homCycleOfHom homId)

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}
  {Z : SSet.{u + 1}} {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})}
  {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z}
  {hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i}
  {y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌}
  {x : (InfinityCat.fibre q y : SSet.{u + 1}) _⦋0⦌}

/-- Modules isomorphic to orthogonal ones are orthogonal. -/
theorem IsOrthogonalModule.of_iso
    {M L : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj}
    (e : hoObj (moduleObject (algebraOf ((smoothPoints.algebra Y).app _ y)) M) ≅
      hoObj (moduleObject _ L))
    (hL : IsOrthogonalModule hi y x L) : IsOrthogonalModule hi y x M := by
  obtain ⟨c, hc⟩ := exists_homMk_chainMapEdge e.hom
  obtain ⟨d, hd⟩ := exists_homMk_chainMapEdge e.inv
  refine hL.of_homClass c d (add_zero 0) ((DGModule.homComp_homClass _ _ _).trans ?_)
  exact (homMk_chainMapEdge_eq_iff.1 (((homMk_chainMapEdge_comp c d).symm.trans
    ((congrArg₂ (· ≫ ·) hc hd).trans e.hom_inv_id)).trans homMk_chainMapEdge_id.symm)).trans
    (congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl)))

variable (hN : IsConicalSupportCondition Y N)
  (hnoeth : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, IsNoetherianRing
    (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hfin : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : ℤ),
    (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).HasFiniteHomology m)
  (hrel : ∀ (y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge y y')
    (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ y')).1),
    (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge →
      Function.Bijective (DG.tangentClassMap φ))
  [InnerFibration q] [Quasicategory (smoothPoints Y : SSet.{u + 1})]

omit [InnerFibration q] [Quasicategory (smoothPoints Y : SSet.{u + 1})] in
/-- The value of a sheaf at the end of an edge is the base change of that at its start. -/
theorem nonempty_iso_baseChange_sectionValue (G : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (f : SSet.Edge y y')
    (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ y')).1)
    (hφ : (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge)
    {M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj}
    (hM : sectionValue Y G y.1 = tupleVertex (oneTuple _ M))
    {M' : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y')).1.obj}
    (hM' : sectionValue Y G y'.1 = tupleVertex (oneTuple _ M')) :
    Nonempty (hoObj (moduleObject (algebraOf ((smoothPoints.algebra Y).app _ y'))
      (M.baseChange φ.hom)) ≅ hoObj (moduleObject _ M')) := by
  obtain ⟨w, hw, hwp, hw₁, hw₀⟩ :=
    exists_isCoCartesianEdge_sectionValue G φ (f.map (smoothPoints Y).ι) hφ.symm
  obtain ⟨z, hz, hiso⟩ :=
    exists_hoObj_iso_baseChange_of_isCoCartesianEdge φ hw hwp (hw₁.trans hM)
  obtain rfl : z = moduleObject _ M' := Subtype.ext (Subtype.ext (hz.trans (hw₀.trans hM')))
  exact hiso

include hN hnoeth hfin hrel in
/-- **Orthogonality of the values of a sheaf to a section is carried along edges.** -/
theorem IsOrthogonalModule.of_sectionValue
    (F : (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}) _⦋0⦌)
    (hx : x.1 = (coCartesianSectionsEval q
      (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) y).app _ F)
    {y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (f : SSet.Edge y y')
    {x' : (InfinityCat.fibre q y' : SSet.{u + 1}) _⦋0⦌}
    (hx' : x'.1 = (coCartesianSectionsEval q
      (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) y').app _ F)
    (G : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj}
    (hM : sectionValue Y G y.1 = tupleVertex (oneTuple _ M))
    {M' : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y')).1.obj}
    (hM' : sectionValue Y G y'.1 = tupleVertex (oneTuple _ M'))
    (h : IsOrthogonalModule hi y x M) : IsOrthogonalModule hi y' x' M' := by
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_smoothPoints f
  obtain ⟨i⟩ := nonempty_iso_baseChange_sectionValue G f φ hφ hM hM'
  obtain ⟨e, he, hec⟩ := exists_isCoCartesianEdge_eval F f
  exact IsOrthogonalModule.of_iso i.symm (IsOrthogonalModule.baseChange hN hnoeth hfin hrel f φ hφ
    (SSet.Edge.mk e.edge (e.src_eq.trans hx.symm) (e.tgt_eq.trans hx'.symm)) he hec h)

variable (hi) in
include hi hN hnoeth hfin hrel in
/-- **Vanishing of a section orthogonal to the supported sheaves.**  Suppose that restriction of
sections along `j` is fully faithful, that every vertex of `j` receives an edge from `y₀`, that
the charts out of `y₀` cover it and that on each of them every supported module lies in each
class closed under cofibres and retracts holding the values of the supported sheaves.  A section
whose value at `y₀` receives nothing from the values of the supported sheaves is zero. -/
theorem isZeroVertex_of_orthogonal_values {K : SSet.{u + 1}}
    (j : K ⟶ (smoothPoints Y : SSet.{u + 1}))
    [Quasicategory (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
      SSet.{u + 1})]
    [Quasicategory (coCartesianSections q
      (j ▷ Δ[0] ≫ fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})]
    (hres : Quasicategory.IsFullyFaithful
      (coCartesianSectionsRestrict q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) j))
    (y₀ : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (hlev : ∀ c : K _⦋0⦌, Nonempty (Edge y₀ (j.app _ c)))
    {ι : Type*} (yc : ι → (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : ∀ c, SSet.Edge y₀ (yc c))
    (φ : ∀ c, (algebraOf ((smoothPoints.algebra Y).app _ y₀)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ (yc c))).1)
    (hφ : ∀ c, (algebraEdge (φ c)).edge = (smoothPoints.algebra Y).app _ (f c).edge)
    (hcover : ∀ p, ∃ c,
      p ∈ Set.range (PrimeSpectrum.comap (CommDGAlgCat.zeroHomologyMap (φ c)).toRingHom))
    (hgen : ∀ c, ∀ Q : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ (yc c))).1.obj →
        Prop, SemifreeModule.IsCofibreClosed Q →
      (∀ {L L' : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ (yc c))).1.obj}
        (a : L.toDGModule ⟶ L'.toDGModule) (b : L'.toDGModule ⟶ L.toDGModule),
        homClass (homCycleOfHom (a ≫ b)) = homId L.toDGModule → Q L' → Q L) →
      (∀ G : (QCoh Y : SSet.{u + 1}) _⦋0⦌, G ∈ (supportedCoherent Y N).obj (op ⦋0⦌) → ∀ M,
        sectionValue Y G (yc c).1 = tupleVertex (oneTuple _ M) → Q M) →
      ∀ M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ (yc c))).1.obj,
        M.toDGModule.IsCoherent → DG.mapSupport M ⊆ N (yc c) → Q M)
    (F : (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}) _⦋0⦌)
    (horth : ∀ (G : (QCoh Y : SSet.{u + 1}) _⦋0⦌), G ∈ (supportedCoherent Y N).obj (op ⦋0⦌) →
      ∀ (x₀ : (InfinityCat.fibre q y₀ : SSet.{u + 1}) _⦋0⦌),
        x₀.1 = (coCartesianSectionsEval q
          (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) y₀).app _ F →
        ∀ M, sectionValue Y G y₀.1 = tupleVertex (oneTuple _ M) →
          IsOrthogonalModule hi y₀ x₀ M) :
    IsZeroVertex (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
      SSet.{u + 1}) F := by
  obtain ⟨x₀, hx₀⟩ := exists_fibreVertex_eval (q := q) y₀ F
  refine isZeroVertex_of_isOrthogonalModule_charts hN hnoeth hfin hrel hi j hres y₀ hlev yc F
    (fun h => ?_) fun c x hx M hMc hMs => ?_
  · choose xc hxc using fun c => exists_fibreVertex_eval (q := q) (yc c) F
    choose e he hec using fun c => exists_isCoCartesianEdge_eval F (f c)
    exact ⟨y₀, x₀, isZeroVertex_of_forall_coCartesianEdge hN hnoeth hfin hrel hi f φ hφ hcover
      (xc := xc)
      (fun c => SSet.Edge.mk (e c).edge ((e c).src_eq.trans hx₀.symm)
        ((e c).tgt_eq.trans (hxc c).symm)) he hec
      fun c => IsFibreZero.isZeroVertex ((hxc c).symm ▸ h c), hx₀⟩
  · have := hnoeth (yc c)
    have hst := (hi.isStableCategory_isPresentable_fibre
      (fun y => have := hnoeth y; isStableCategory_supportedModulesFibre)
      (exists_small_equivalence_supportedModules Y N) (yc c)).1
    refine hgen c (IsOrthogonalModule hi (yc c) x) (isCofibreClosed_isOrthogonalModule hst)
      (fun a b h hL => hL.of_retract a b h) (fun G hG M' hM' => ?_) M hMc hMs
    obtain ⟨M₀, hM₀⟩ := exists_sectionValue_eq G (y := y₀.1)
      (R := algebraOf ((smoothPoints.algebra Y).app _ y₀)) (algebraVertex_algebraOf _).symm
    exact IsOrthogonalModule.of_sectionValue hN hnoeth hfin hrel F hx₀ (f c) hx G hM₀ hM'
      (horth G hG x₀ hx₀ M₀ hM₀)

end DerivedGeometry.Prestack

end
