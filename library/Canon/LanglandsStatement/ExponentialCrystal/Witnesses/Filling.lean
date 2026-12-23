import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.Frames
import Canon.Lemmas.DerivedGeometry.FlatDescent.SimplicialComplexLifting
import Canon.Lemmas.InfinityCat.PrLDuality.NerveTrivialFibration

/-!
# Maps of nilpotent displacement have paths of exponentials
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory SSet
open DerivedGeometry CommDGAlgCat CoherentNerve InfinityCat

namespace LanglandsStatement.CyclePoint

variable {k : Type u} [CommRing k] {X Y Z : CyclePoint k} {d d' : SimplexCategoryᵒᵖ}

theorem isNilpotent_toZeroHomology_map {R S : CommDGAlgCat.{u} k} (φ : R ⟶ S) {z : zeroCycles R}
    (hz : IsNilpotent (toZeroHomology R z)) : IsNilpotent (toZeroHomology S (zeroCyclesMap φ z)) :=
  hz.map (zeroHomologyMap φ)

variable (k) in
/-- The maps of algebras along which the displacement of the point is nilpotent in homology. -/
def nilpotentMaps : SimplicialSubcategory (semifreeAlgebras k).Obj (CyclePoint k) where
  obj X := X.alg
  hom X Y :=
    { obj := fun d => {F | IsNilpotent (toZeroHomology _ (shift X Y F))}
      map := fun θ F hF => by
        change IsNilpotent (toZeroHomology _ (shift X Y _))
        rw [shift_map]
        exact isNilpotent_toZeroHomology_map _ hF }
  id_mem X := by
    change IsNilpotent (toZeroHomology _ (shift X X _))
    rw [homEquiv'_id]
    have h : toZeroHomology _ (shift X X (sId X.alg (op ⦋0⦌))) = 0 := by
      rw [shift_id, map_zero]
    exact h ▸ IsNilpotent.zero
  comp_mem {X Y Z d a b} ha hb := by
    change IsNilpotent (toZeroHomology _ (shift X Z (sComp a b)))
    rw [shift_comp, map_add]
    exact (Commute.all _ _).isNilpotent_add (isNilpotent_toZeroHomology_map _ ha) hb

/-- Forgetting the path. -/
def forget (X Y : CyclePoint k) : paths X Y ⟶ ((nilpotentMaps k).hom X Y : SSet.{u}) where
  app _ := ↾fun p => ⟨p.1.1, _, p.2.pow_eq_zero⟩
  naturality _ _ _ := rfl

variable (k) in
/-- Forgetting the paths. -/
def forgetPaths : EnrichedFunctor SSet.{u} (ForgetEnrichment SSet.{u} (CyclePoint k))
    (nilpotentMaps k).Obj where
  obj X := ForgetEnrichment.to (C := CyclePoint k) SSet.{u} X
  map X Y := forget X Y
  map_id X := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext ?_)
    exact (congrArg (fun φ => φ.app d PUnit.unit) ((nilpotentMaps k).inclusion.map_id X)).symm
  map_comp X Y Z := rfl

/-- The coefficients of `dt` of the paths. -/
def boundCoeff (X Y : CyclePoint k) (n : ℕ) : paths X Y ⟶ setOf (degreeOne Y.alg.1) where
  app d := ↾fun p => (⟨p.1.2.snd.coeff n, p.2.snd_mem n⟩ : (formsAlg Y.alg.1 d).deg 1)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (Polynomial.coeff_map _ n)

variable [Algebra ℚ k]

/-- Paths on the boundary of a simplex of maps with nilpotent displacement extend. -/
theorem rlp_forget (P Q : CyclePoint k) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (forget P Q) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {t b} sq => ?_⟩
  suffices ∃ p : (paths P Q) _⦋n⦌, (forget P Q).app _ p = yonedaEquiv b ∧
      ∂Δ[n].ι ≫ yonedaEquiv.symm p = t by
    obtain ⟨p, hp, hpt⟩ := this
    refine ⟨⟨⟨yonedaEquiv.symm p, hpt, yonedaEquiv.injective ?_⟩⟩⟩
    exact (yonedaEquiv_comp _ _).trans ((congrArg _ (Equiv.apply_symm_apply _ _)).trans hp)
  let F : ((nilpotentMaps k).hom P Q : SSet.{u}) _⦋n⦌ := yonedaEquiv b
  obtain _ | n := n
  · obtain ⟨p, hp, -⟩ := exists_isExpPath (shift P Q F.1) F.2 (fun _ => 0) (fun _ => zero_mem _) 0
    exact ⟨⟨(F.1, p), hp⟩, rfl, boundary.hom_ext₀⟩
  · let x (j : Fin (n + 2)) : (paths P Q) _⦋n⦌ := yonedaEquiv (boundary.ι j ≫ t)
    choose g hg using fun m => (cycleBounding Q.alg.1).fill _
      (isSphere_of_boundary (t ≫ boundCoeff P Q m))
    let N : ℕ := (Finset.univ.sup fun j =>
      max (x j).1.2.fst.natDegree (x j).1.2.snd.natDegree) + 1
    obtain ⟨p, hp, hφ⟩ := exists_isExpPath (shift P Q F.1) F.2 (fun m => (g m).1)
      (fun m => (g m).2) N
    refine ⟨⟨(F.1, p), hp⟩, rfl, boundary.hom_ext fun j => yonedaEquiv.injective ?_⟩
    rw [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp]
    refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_
    have hF : (x j).1.1 = (sHom P.alg Q.alg).δ j F.1 := by
      have h := congrArg (fun v => yonedaEquiv (boundary.ι j ≫ v)) sq.w
      simp only [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp] at h
      exact congrArg Subtype.val h
    have hx : max (x j).1.2.fst.natDegree (x j).1.2.snd.natDegree < N :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun j =>
        max (x j).1.2.fst.natDegree (x j).1.2.snd.natDegree) (Finset.mem_univ j))
    have hN (m : ℕ) (hm : N ≤ m) : (x j).1.2.fst.coeff m = 0 ∧ (x j).1.2.snd.coeff m = 0 :=
      ⟨Polynomial.coeff_eq_zero_of_natDegree_lt (((le_max_left _ _).trans_lt hx).trans_le hm),
        Polynomial.coeff_eq_zero_of_natDegree_lt (((le_max_right _ _).trans_lt hx).trans_le hm)⟩
    have hs : IsExpPath (zeroCyclesMap ((tensorForms Q.alg.1).map (SimplexCategory.δ j).op)
        (shift P Q F.1)) (x j).1.2 :=
      (congrArg (shift P Q) hF).trans (shift_map _ _) ▸ (x j).2
    exact Subtype.ext (Prod.ext hF.symm (hφ _ _ hs (fun m _ => (congrArg Subtype.val (hg m j)).symm)
      hN))

end LanglandsStatement.CyclePoint
