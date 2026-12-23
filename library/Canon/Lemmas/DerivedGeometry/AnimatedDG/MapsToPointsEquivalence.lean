import Canon.Lemmas.DerivedGeometry.AnimatedDG.CellularFilling
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MapsToPoints
import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPointsRestriction
import Canon.Lemmas.HigherCat.SphereLiftEquivalence

/-!
# Cellular families corepresent strict families of points

Over a `ℚ`-algebra a cellular family of points in a semifree algebra `R` makes the maps out of `R`
into the strict families, up to weak equivalence: a sphere of maps whose image is filled is filled
by maps, and the degenerate filler deforms to their image relative to the boundary.

* `DerivedGeometry.simplexFold`: the map from the cylinder on `Δᵐ` to `Δᵐ⁺¹` joining two faces.
* `DerivedGeometry.CellularPoints.isWeakEquivalence_mapsToPoints`: the theorem.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry

/-- The map from the cylinder on `Δᵐ` to `Δᵐ⁺¹` whose ends are the faces `1` and `0`. -/
def simplexFold (m : ℕ) : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + 1] where
  app d := ↾fun q => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    { toFun := fun j => if (SSet.stdSimplex.objEquiv q.2).toOrderHom j = 0 then
          (1 : Fin (m + 2)).succAbove ((SSet.stdSimplex.objEquiv q.1).toOrderHom j)
        else ((SSet.stdSimplex.objEquiv q.1).toOrderHom j).succ
      monotone' := fun j j' h => by
        have hs := (SSet.stdSimplex.objEquiv q.1).toOrderHom.monotone h
        have ht := (SSet.stdSimplex.objEquiv q.2).toOrderHom.monotone h
        dsimp only
        split_ifs with a a'
        · exact (Fin.strictMono_succAbove _).monotone hs
        · refine le_trans ?_ (Fin.succ_le_succ_iff.2 hs)
          rcases Fin.castSucc_lt_or_lt_succ (1 : Fin (m + 2))
            ((SSet.stdSimplex.objEquiv q.1).toOrderHom j) with h' | h'
          · rw [Fin.succAbove_of_castSucc_lt _ _ h']
            exact Fin.castSucc_le_succ _
          · rw [Fin.succAbove_of_lt_succ _ _ h']
        · exact absurd (le_antisymm (ht.trans (le_of_eq ‹_›)) (Fin.zero_le _)) a
        · exact Fin.succ_le_succ_iff.2 hs })
  naturality _ _ _ := rfl

theorem ι₀_simplexFold (m : ℕ) :
    (SSet.ι₀ : (Δ[m] : SSet.{u}) ⟶ _) ≫ simplexFold m = SSet.stdSimplex.δ 1 := by
  refine NatTrans.ext (funext fun d => ?_)
  ext x
  apply SSet.stdSimplex.objEquiv.injective
  ext j : 3
  rfl

theorem ι₁_simplexFold (m : ℕ) :
    (SSet.ι₁ : (Δ[m] : SSet.{u}) ⟶ _) ≫ simplexFold m = SSet.stdSimplex.δ 0 := by
  refine NatTrans.ext (funext fun d => ?_)
  ext x
  apply SSet.stdSimplex.objEquiv.injective
  ext j : 3
  rfl

/-- A simplex of the boundary times the interval goes to a face other than the face `0`, and
followed by the degeneracy to the simplex of the boundary. -/
theorem simplexFold_boundary {m : ℕ} {d : SimplexCategoryᵒᵖ}
    (q : ((Δ[m] : SSet.{u}) ⊗ Δ[1]).obj d)
    (hq : q.1 ∈ (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).obj d) :
    ∃ i : Fin (m + 1),
      (∀ j, (SSet.stdSimplex.objEquiv ((simplexFold m).app d q)).toOrderHom j ≠ i.succ) ∧
        SSet.stdSimplex.objEquiv ((simplexFold m).app d q) ≫ SimplexCategory.σ (0 : Fin (m + 1)) =
          SSet.stdSimplex.objEquiv q.1 := by
  obtain ⟨i, hi⟩ :=
    (SSet.mem_boundary_iff_notMem_range (n := m) (d := d.unop.len) q.1).1 hq
  refine ⟨i, fun j => ?_, ?_⟩
  · change (if _ then _ else _ : Fin (m + 2)) ≠ _
    have hne : (SSet.stdSimplex.objEquiv q.1).toOrderHom j ≠ i := fun e => hi ⟨j, e⟩
    generalize (SSet.stdSimplex.objEquiv q.1).toOrderHom j = a at hne
    split_ifs
    · revert hne
      refine Fin.cases ?_ (fun b => ?_) a
      · intro _
        rw [Fin.succAbove_ne_zero_zero (by simp)]
        exact (Fin.succ_ne_zero i).symm
      · intro hne
        rw [Fin.succAbove_of_lt_succ _ _ (by simp [Fin.lt_def])]
        exact fun e => hne (Fin.succ_injective _ e)
    · exact fun e => hne (Fin.succ_injective _ e)
  · ext j : 3
    change Fin.predAbove 0 (if _ then _ else _ : Fin (m + 2)) = _
    generalize (SSet.stdSimplex.objEquiv q.1).toOrderHom j = a
    split_ifs
    · refine Fin.cases ?_ (fun b => ?_) a
      · rw [Fin.succAbove_ne_zero_zero (by simp)]
        simp
      · rw [Fin.succAbove_of_lt_succ _ _ (by simp [Fin.lt_def])]
        simp
    · simp

variable {k : Type u} [CommRing k] [Algebra ℚ k] {K : SSet.{u}}
  {p : K ⟶ nerve (PolynomialAlgebraCat k)} {R : CommDGAlgCat.{u} k}

/-- An algebra with free generators is semifree. -/
theorem FreeGenerators.isSemifree (G : FreeGenerators R) : IsSemifree R :=
  ⟨G.Index, G.order, G.gen, G.degree, G.gen_mem,
    fun i hi => mul_self_eq_zero_of_odd hi (G.gen_mem i), G.basis, G.basis_eq⟩

/-- **Cellular families corepresent the strict families of points.** -/
theorem CellularPoints.isWeakEquivalence_mapsToPoints {c : PointsFamily p (cycleAlgebra R)}
    (hc : CellularPoints c) (S : CommDGAlgCat.{u} k) :
    HigherCat.IsWeakEquivalence (mapsToPoints c S) := by
  have := kanComplex_mapsUnderForms (R := R) S hc.gens.isSemifree
  have := kanComplex_strictPoints p S
  refine HigherCat.isWeakEquivalence_of_sphere_lifts _ fun m b C hC => ?_
  let c' : (strictPoints p S).obj (op ⦋m⦌) := SSet.yonedaEquiv C
  let bd (r : ℕ) (θ : op ⦋m⦌ ⟶ op ⦋r⦌) (hr : r < m) :
      ((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex) : SSet).obj (op ⦋r⦌) :=
    ⟨SSet.stdSimplex.objEquiv.symm θ.unop, by
      rw [SSet.boundary_obj_eq_univ r m hr]; trivial⟩
  let g (r : ℕ) (θ : op ⦋m⦌ ⟶ op ⦋r⦌) (hr : r < m) : R ⟶ (tensorForms S).obj (op ⦋r⦌) :=
    mapsUnderFormsEquiv R S (op ⦋r⦌) (b.app _ (bd r θ hr))
  have hC' : ∀ {l : SimplexCategoryᵒᵖ} (f : l.unop ⟶ ⦋m⦌),
      C.app l (SSet.stdSimplex.objEquiv.symm f) = (strictPoints p S).map f.op c' := fun {l} f => by
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply C]
    exact SSet.yonedaEquiv_symm_app_objEquiv_symm c' f
  obtain ⟨a, ha, h, h₀, hj⟩ := hc.exists_filler c' g
    (fun r r' θ φ hr hr' => (mapsUnderFormsEquiv_map φ _).symm.trans
      (congrArg (mapsUnderFormsEquiv R S (op ⦋r'⦌))
        (NatTrans.naturality_apply b φ (bd r θ hr)).symm))
    (fun r θ hr => (hC' θ.unop).symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hC (op ⦋r⦌)) (bd r θ hr)))
  let a' : (mapsUnderForms R S : SSet.{u}).obj (op ⦋m⦌) := (mapsUnderFormsEquiv R S _).symm a
  have ha' : (mapsToPoints c S).app (op ⦋m⦌) a' = c.postcomp (cycleAlgebraMap a) :=
    congrArg (fun f => c.postcomp (cycleAlgebraMap f)) (Equiv.apply_symm_apply _ a)
  refine ⟨SSet.yonedaEquiv.symm a', ?_, simplexFold m ≫ SSet.yonedaEquiv.symm h, ?_, ?_, ?_⟩
  · cases m with
    | zero => exact SSet.boundary.hom_ext₀
    | succ n =>
      refine SSet.boundary.hom_ext fun i => ?_
      rw [← Category.assoc, SSet.boundary.ι_ι]
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      apply (mapsUnderFormsEquiv R S (op ⦋n⦌)).injective
      refine (mapsUnderFormsEquiv_map _ a').trans ?_
      rw [Equiv.apply_symm_apply, ha n _ n.lt_succ_self, SSet.yonedaEquiv_comp]
      refine congrArg (fun x => mapsUnderFormsEquiv R S (op ⦋n⦌) (b.app _ x)) (Subtype.ext ?_)
      apply SSet.stdSimplex.objEquiv.injective
      exact (Category.id_comp _).symm
  · rw [← Category.assoc, ι₀_simplexFold]
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    refine (hj 1 (by simp)).trans ?_
    rw [← Functor.map_comp_apply, ← op_comp, ← Fin.succ_zero_eq_one,
      SimplexCategory.δ_comp_σ_succ, op_id, Functor.map_id_apply]
  · rw [← Category.assoc, ι₁_simplexFold]
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact h₀.trans ha'.symm
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun q => ?_)
    let q' : ((Δ[m] : SSet.{u}) ⊗ Δ[1]).obj d := (q.1.1, q.2)
    obtain ⟨i, hi, hσ⟩ := simplexFold_boundary q' q.1.2
    change (SSet.yonedaEquiv.symm h).app d ((simplexFold m).app d q') = C.app d q.1.1
    generalize hf : SSet.stdSimplex.objEquiv ((simplexFold m).app d q') = f at hi hσ
    rw [← SSet.stdSimplex.objEquiv.symm_apply_apply ((simplexFold m).app d q'), hf,
      ← SSet.stdSimplex.objEquiv.symm_apply_apply q.1.1]
    refine (SSet.yonedaEquiv_symm_app_objEquiv_symm h f).trans
      (Eq.trans ?_ (hC' _).symm)
    rw [← hσ, ← SimplexCategory.factor_δ_spec f i.succ hi, op_comp, Functor.map_comp_apply,
      hj i.succ (Fin.succ_ne_zero i), ← Functor.map_comp_apply, ← Functor.map_comp_apply]
    exact congrArg (fun θ => (strictPoints p S).map θ c') (by simp [← op_comp])

end DerivedGeometry
