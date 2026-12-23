import Canon.DerivedGeometry.NegatedSheaves
import Canon.Lemmas.DerivedGeometry.ZeroSheaf

/-!
# The zero sheaf is negated by every loop

Negation of the module without generators is the identity, so every loop over a constant algebra
negates the zero sheaf.

## Main results

* `DerivedGeometry.Prestack.isNegatedBy_zeroSheaf`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- Negation of the module without generators is the identity. -/
private theorem negHom_zero (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (zeroSemifreeTuple R).negHom = 𝟙 (show (moduleTuples k).Obj from zeroSemifreeTuple R) :=
  Subtype.ext (NatTrans.ext (funext fun _ => hom_zeroSemifreeTuple_ext rfl rfl))

/-- A vertex of the family of modules is that of its object. -/
private theorem vertex_eq (S : (moduleFamily k) _⦋0⦌) :
    S = (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (S.obj ⟨⟨0⟩⟩)) := by
  have : Subsingleton (Fin ((unop (op ⦋0⦌)).len + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  refine EnrichedFunctor.ext _ (fun ⟨⟨i⟩⟩ => by rw [Subsingleton.elim i 0]; rfl) fun i j => ?_
  obtain ⟨⟨i⟩⟩ := i
  obtain ⟨⟨j⟩⟩ := j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  refine (Category.comp_id _).trans ?_
  ext d σ
  exact (CoherentNerve.map_app_eq_constSimplex S (𝟙 _)
    (fun p => SimplicialThickening.hom_ext _ _ p _ fun t => by
      obtain rfl : t = ⟨0⟩ := Subsingleton.elim _ _
      exact ⟨fun _ => by simp [SimplicialThickening.id_I],
        fun _ => SimplicialThickening.Path.left p⟩) d σ).trans
    (congrArg (CoherentNerve.constSimplex · d) ((CoherentNerve.underlying S).map_id _))

variable [Algebra ℚ k] {Y : Prestack k}

/-- The zero sheaf is negated by every loop over a constant algebra. -/
theorem isNegatedBy_zeroSheaf (e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌) (R : (DGAlgebra k) _⦋0⦌)
    (he : e.1.2 = (DGAlgebra k).σ 0 R) : IsNegatedBy Y (zeroSheaf Y) e := by
  let v := (zeroSheafSection k).app _ R
  have hs : sectionMap Y (zeroSheaf Y) = dgPoints.algebra Y ≫ zeroSheafSection k :=
    (homVertexEquiv _ _).symm_apply_apply _
  have hy : (dgPoints.algebra Y).app _ ((dgPoints Y : SSet.{u + 1}).δ 1 e) = R := by
    refine (NatTrans.naturality_apply (dgPoints.algebra Y) (SimplexCategory.δ 1).op e).trans ?_
    refine (congrArg ((DGAlgebra k).δ 1) he).trans ?_
    exact SSet.δ_comp_σ_succ_apply 0 R
  have hv : (sectionMap Y (zeroSheaf Y)).app _ ((dgPoints Y : SSet.{u + 1}).δ 1 e) = v := by
    rw [hs]; exact congrArg ((zeroSheafSection k).app _) hy
  have hn : SemifreeTuple.negEdge (v.obj ⟨⟨0⟩⟩) = (moduleFamily k).σ 0 v := by
    rw [vertex_eq v]
    change (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (SemifreeTuple.negHom (zeroSemifreeTuple (R.obj ⟨⟨0⟩⟩)))) = _
    refine Eq.trans ?_ (NatTrans.naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj)
      (SimplexCategory.σ (0 : Fin 1)).op _)
    refine congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app _) ?_
    refine Eq.trans ?_ (nerve.σ₀_mk₀_eq _).symm
    exact congrArg ComposableArrows.mk₁ (negHom_zero _)
  refine ⟨(moduleFamily k).σ 0 ((moduleFamily k).σ 0 v), ?_, ?_, ?_, ?_⟩
  · refine (DerivedGeometry.Mod _).map _ ((DerivedGeometry.Mod _).map _ ?_)
    refine (vertex_mem_fibre_iff _ _ _).2 ?_
    rw [hy]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (zeroSheafSection_toAlgebra k) _) R
  · rw [hs]
    refine (SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).trans ?_
    refine (congrArg _ (SSet.δ_comp_σ_succ_apply 0 _)).trans ?_
    exact ((congrArg ((zeroSheafSection k).app _) he).trans
      (NatTrans.naturality_apply (zeroSheafSection k) (SimplexCategory.σ (0 : Fin 1)).op R)).symm
  · rw [hv, hn]
    exact SSet.δ_comp_σ_succ_apply 0 _
  · rw [hv]
    exact SSet.δ_comp_σ_self_apply 0 _

end DerivedGeometry.Prestack

end
