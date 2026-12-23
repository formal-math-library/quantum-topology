import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.RanContractible.MinimalModule
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionClasses
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Representatives of coCartesian sections over all semifree algebras

Over a field every coCartesian section of the family of modules over all semifree algebras
receives an invertible edge from the section of base changes of a complex with zero differential:
the ground algebra is strongly initial, so the section is determined by its module there.

## Main results

* `DerivedGeometry.RanContractible.exists_invertibleEdge_sectionsAt`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  MorphismProperty

noncomputable section

namespace InfinityCat

/-- An edge between images along a trivial fibration lifts with given ends. -/
theorem exists_edge_map_eq_of_rlp {A B : SSet.{u}} {f : A ⟶ B}
    (hf : (monomorphisms SSet.{u}).rlp f) {x y : A _⦋0⦌} (g : Edge (f.app _ x) (f.app _ y)) :
    ∃ e : Edge x y, (e.map f).edge = g.edge := by
  obtain ⟨σ, hx, hy⟩ := exists_boundary_one x y
  have sq : CommSq σ ∂Δ[1].ι f (SSet.yonedaEquiv.symm g.edge) := ⟨by
    refine ((boundary_ι_comp_eq_iff _ _).2 fun i => ?_).symm
    rw [Equiv.apply_symm_apply, yonedaEquiv_zero, comp_app, ConcreteCategory.comp_apply,
      boundary_ι_app_vertex]
    fin_cases i
    · exact g.tgt_eq.trans (congrArg (f.app _) hy).symm
    · exact g.src_eq.trans (congrArg (f.app _) hx).symm⟩
  have := hf _ (monomorphisms.infer_property (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι)
  refine ⟨(edgeOfHom sq.lift).ofEq
    ((congrArg (fun φ => φ.app _ (boundaryVertex 0 0)) sq.fac_left).trans hx)
    ((congrArg (fun φ => φ.app _ (boundaryVertex 0 1)) sq.fac_left).trans hy), ?_⟩
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg _ sq.fac_right).trans (Equiv.apply_symm_apply _ _))

end InfinityCat

namespace DerivedGeometry.RanContractible

open InfinityCat (sectionsAt NFin)

variable {k : Type u} [Field k] [Algebra ℚ k]

/-- **Every coCartesian section over all semifree algebras receives an invertible edge from the
section of base changes of a complex with zero differential.** -/
theorem exists_invertibleEdge_sectionsAt
    (hq : InfinityCat.IsCoCartesianFibration (moduleFamilyProj k))
    (a : (sectionsAt (moduleFamilyProj k) (𝟙 (DGAlgebra k) ▷ NFin.{u + 1}) (NFin.pt 1) :
        SSet.{u + 1}) _⦋0⦌) :
    ∃ V : SemifreeModule (groundAlgebra k).obj, (∀ i, V.differential i = 0) ∧
      ∃ a' : (sectionsAt (moduleFamilyProj k) (𝟙 (DGAlgebra k) ▷ NFin.{u + 1}) (NFin.pt 1) :
          SSet.{u + 1}) _⦋0⦌,
        sectionsAt.value _ _ _ a' = baseChangeSection V ∧
          ∃ e : SSet.Edge a' a, InfinityCat.IsInvertibleEdge e := by
  have := quasicategory_dgAlgebra k
  have := InfinityCat.quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
  let q := moduleFamilyProj k
  let g : DGAlgebra k ⊗ NFin.{u + 1} ⟶ DGAlgebra k ⊗ NFin.{u + 1} :=
    𝟙 (DGAlgebra k) ▷ NFin.{u + 1}
  let v₀ := algebraVertex (groundSemifree k)
  obtain ⟨e, he₂, he₁, he⟩ := hq.exists_evaluation_trivialFibration_of_isStronglyInitial
    (g := g) (isStronglyInitial_groundSemifree k) (t := (Mod v₀).ι) (π := modProj v₀) (by
      rw [show g = 𝟙 _ from id_whiskerRight _ _, Category.comp_id]
      exact Prestack.isPullback_mod v₀)
  -- evaluation on the sections over the set with one point
  let S₀ := (sectionsAt q g (NFin.pt 1) : SSet.{u + 1})
  have hmem : Subcomplex.range ((sectionsAt q g (NFin.pt 1)).ι ≫ e) ≤
      InfinityCat.underlying (modProj v₀) := InfinityCat.range_le_fibre _ _ _ (by
    rw [Category.assoc, he₂]
    exact InfinityCat.fibre_ι_comp _ _)
  let ev : S₀ ⟶ moduleCategory (groundSemifree k) := Subcomplex.lift _ hmem
  have hev : (monomorphisms SSet.{u + 1}).rlp ev := by
    have hle : sectionsAt q g (NFin.pt 1) =
        (InfinityCat.underlying (modProj v₀)).preimage e := by
      change InfinityCat.fibre (InfinityCat.coCartesianSectionsProj q g) _ = _
      rw [show InfinityCat.coCartesianSectionsProj q g = e ≫ modProj v₀ from he₂.symm]
      rfl
    have : IsIso (Subcomplex.homOfLE hle.le) := ⟨Subcomplex.homOfLE hle.ge, rfl, rfl⟩
    have key : ev = Subcomplex.homOfLE hle.le ≫
        (InfinityCat.underlying (modProj v₀)).fromPreimage e := by
      rw [← cancel_mono (InfinityCat.underlying (modProj v₀)).ι]
      exact (Subcomplex.lift_ι _ hmem).trans ((congrArg (Subcomplex.homOfLE hle.le ≫ ·)
        (Subcomplex.fromPreimage_ι _ e)).trans rfl).symm
    rw [key]
    exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _)
      (InfinityCat.rlp_fibreComp he (modProj v₀) (NFin.pt 1))
  have := quasicategory_moduleCategory (groundSemifree k)
  have : Quasicategory S₀ := quasicategory_of_trivialFibrations hev
  have hequiv : InfinityCat.IsEquivalence ev := InfinityCat.isEquivalence_of_trivialFibration _
    fun n => hev _ (monomorphisms.infer_property _)
  have hval : ∀ b : S₀ _⦋0⦌, (moduleCategoryIncl (groundSemifree k)).app _ (ev.app _ b) =
      (sectionsAt.value q g (NFin.pt 1) b).app _ v₀ := fun b =>
    Eq.trans (congrArg (fun φ => φ.app _ b)
      (show ev ≫ moduleCategoryIncl _ = (sectionsAt q g (NFin.pt 1)).ι ≫
          lift (SSet.const v₀) (𝟙 _) ≫
            MonoidalClosed.uncurry ((InfinityCat.coCartesianSections q g).ι ≫ fst _ _) by
        rw [← Category.assoc]
        exact (congrArg (· ≫ _) (Subcomplex.lift_ι _ hmem)).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) he₁))))
      (congrArg ((MonoidalClosed.uncurry ((InfinityCat.coCartesianSections q g).ι ≫ fst _ _)).app _)
        (Prod.ext (SSet.const_app_vertex v₀ ((sectionsAt q g (NFin.pt 1)).ι.app _ b))
          (congrArg ((sectionsAt q g (NFin.pt 1)).ι.app _) (SSet.const_app_vertex b v₀).symm)))
  obtain ⟨V, hV, v, hv, e₁, he₁'⟩ := exists_invertibleEdge_baseChangeSection (ev.app _ a)
  obtain ⟨h, hh⟩ := sectionsAt.exists_lift (q := q) (G := g) (t := NFin.pt 1)
    (fst (DGAlgebra k) (Δ[0] : SSet.{u + 1}) ≫ baseChangeSection V) (by
      rw [Category.assoc]
      refine congrArg (fst _ _ ≫ ·) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · simp [q, g, moduleFamilyProj, baseChangeSection_algebra]
      · simp [q, g, moduleFamilyProj, baseChangeSection_toNFin])
    (fun y t => by
      rw [lift_fst_assoc, Category.id_comp]
      exact isCoCartesianEdge_baseChangeSection V t)
  have hvalue : sectionsAt.value q g (NFin.pt 1) (SSet.yonedaEquiv h) = baseChangeSection V := by
    have hc : (SSet.const (SSet.yonedaEquiv h) : DGAlgebra k ⟶ S₀) =
        SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1}))) ≫ h := by
      rw [const_comp]
      exact congrArg SSet.const (SSet.yonedaEquiv_comp (𝟙 _) h)
    rw [sectionsAt.value, hc, ← lift_whiskerLeft_assoc, hh, lift_fst_assoc, Category.id_comp]
  refine ⟨V, hV, SSet.yonedaEquiv h, hvalue, ?_⟩
  have hmono : Mono (moduleCategoryIncl (groundSemifree k)) := mono_comp _ _
  have : ev.app _ (SSet.yonedaEquiv h) = v := by
    refine injective_of_mono ((moduleCategoryIncl (groundSemifree k)).app _) ?_
    exact (hval _).trans ((congrArg (fun φ => φ.app _ v₀) hvalue).trans hv.symm)
  obtain ⟨f, hf⟩ := InfinityCat.exists_edge_map_eq_of_rlp hev (e₁.ofEq this.symm rfl)
  exact ⟨f, hequiv.isInvertibleEdge_of_map f (InfinityCat.isInvertibleEdge_of_edge_eq
    (f := e₁) hf.symm he₁')⟩

end DerivedGeometry.RanContractible

end
