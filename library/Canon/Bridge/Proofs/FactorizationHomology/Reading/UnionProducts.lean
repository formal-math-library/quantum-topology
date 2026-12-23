/-
Coordinates at families of planes followed by covers are universal.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Coordinates
import Canon.Bridge.Proofs.FactorizationHomology.Products.ProjectedProduct
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Surfaces

/-!
# Products at unions of planes

For the data read from a disk algebra, coordinates at the families of planes, followed by the
morphism of a cover, give a universal functor of several variables into the value at a disjoint
union of planes, when one coordinate is an equivalence.

## Main results

* `FactorizationHomology.Bridge.isUniversal_mult_unionHom`: the universality.
-/

open CategoryTheory CategoryTheory.Limits InfinityCat InfinityCat.OperadicNerve Simplicial Opposite

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam Disk2Op

universe w

/-- The planes kept by a projection. -/
theorem index_planeProj_ne_none_iff {n : ℕ} (i j : Fin n) :
    OperadicNerve.Fam.Hom.index (planeProj.{w} i) j ≠ none ↔ j = i := by
  by_cases h : j = i
  · subst h
    have h₀ := pickComponent_apply.{w} (σ := fun _ : Fin 1 => j)
      (Function.injective_of_subsingleton _) 0
    simp [OperadicNerve.Fam.Hom.index, pick, h₀]
  · have h₀ := pickComponent_eq_inl.{w} (σ := fun _ : Fin 1 => i) (i := j) fun _ e => h e.symm
    simp [OperadicNerve.Fam.Hom.index, pick, h₀, h]

variable {k : Type w} [CommRing k]

/-- The only member of a one-member family is the whole product. -/
theorem isEquivalence_oneEval {X : PrOp.Fam.{w} k} {A : Pr.{w, w, w+1} k} (eX : X = single A) :
    (oneEval eX).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (oneEval eX) (oneIncl eX)
    (eqToIso (oneEval_comp_oneIncl eX).symm)
    (eqToIso (oneIncl_comp_oneEval eX))).isEquivalence_functor

theorem isUniversal_projected_of_eq {X Y Z : PrOp.Fam.{w} k} {A B P : Pr.{w, w, w+1} k} {n : ℕ}
    (hn : X.1 = n) (eY : Y = single B) (eZ : Z = single P) (p : Fin n → (X ⟶ Y))
    (hp : ∀ i j, Hom.index (p i) j ≠ none ↔ Fin.cast hn j = i) (f : X ⟶ Z)
    (hf : IsUniversalHom f) (hi : ∀ j, Hom.index f j ≠ none)
    (one : A.carrier ⥤ Y.total) (hone' : (one ⋙ oneEval eY).IsEquivalence)
    (hone : Canon.IsCocontinuousLinear k (one ⋙ oneEval eY))
    (T : (Fin n → A.carrier) ⥤ X.total)
    (e : ∀ i, T ⋙ Hom.functor (p i) ≅ Pi.eval (fun _ => A.carrier) i ⋙ one)
    (hff : (Functor.pi' fun i => Hom.functor (p i)).FullyFaithful) :
    IsUniversal (piTests fun _ : Fin n => idTests A) (idTests P)
      ((T ⋙ Hom.functor f) ⋙ oneEval eZ) := by
  subst eY eZ hn
  have hsome : ∀ x : Option (Fin (single B).1), x ≠ none ↔ x = some 0 := fun x => by
    rcases x with _ | a
    · simp
    · exact iff_of_true (Option.some_ne_none a)
        (congrArg some (Subsingleton.elim (α := Fin 1) a 0))
  refine IsUniversalHom.isUniversal_projected hf
    (fun j => ?_) p (fun i j => ?_) (one ⋙ oneEval rfl) hone T
    (fun i => Functor.isoWhiskerRight (e i) (oneEval (rfl : single B = single B))) ?_
  · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (hi j)
    exact ha.trans (congrArg some (Subsingleton.elim (α := Fin 1) a 0))
  · by_cases h : j = i
    · rw [if_pos h]
      exact (hsome _).1 ((hp i j).2 (by simp [h]))
    · rw [if_neg h]
      exact not_not.1 fun hne => h (by simpa using (hp i j).1 hne)
  · have := isEquivalence_oneEval (k := k) (rfl : single B = single B)
    exact hff.comp (Functor.FullyFaithful.ofFullyFaithful
      (Functor.pi fun _ : Fin X.1 => oneEval (k := k) (rfl : single B = single B)))

variable {K₀ : Type w} [CommRing K₀] {A : Pr.{w, w, w+1} K₀}
  {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} K₀}

/-- Coordinates at planes, followed by a cover, are universal. -/
theorem isUniversal_mult_unionHom (hA : IsDiskAlgebra false false (PrOp.proj K₀) 𝔸)
    (K : PlaneCoordinates (readFunctor (diskData 𝔸)) A.carrier) {B : Pr.{w, w, w+1} K₀}
    (eB : readObj (diskData 𝔸) ⟨planes 1, K.mem 1⟩ = single B)
    (hone' : (K.one ⋙ oneEval eB).IsEquivalence)
    (hone : Canon.IsCocontinuousLinear K₀ (K.one ⋙ oneEval eB)) {D : Surface.{w + 1} false}
    (hD : D.IsDiskUnion false) (c : DiskCover D) :
    IsUniversal (piTests fun _ : Fin c.card => idTests A)
      (idTests (unaryValue (diskData_proj hA) isDiskFamily_singleObj ⟨D, hD⟩))
      ((K.mult c.card ⋙ (readFunctor (diskData 𝔸)).app
          (X := ⟨planes c.card, K.mem c.card⟩) (Y := singlePart isDiskFamily_singleObj ⟨D, hD⟩)
          c.unionHom) ⋙
        oneEval (readObj_singlePart (diskData_proj hA) isDiskFamily_singleObj ⟨D, hD⟩)) := by
  refine isUniversal_projected_of_eq (card_readObj (diskData_proj hA) _) eB _
    (fun i => readHom (diskData 𝔸) (X := ⟨planes c.card, K.mem c.card⟩)
      (Y := ⟨planes 1, K.mem 1⟩) (planeProj i))
    (fun i j => (ne_none_iff_of_readHom (diskData_proj hA) _ j).trans
      (index_planeProj_ne_none_iff i _))
    (readHom (diskData 𝔸) (X := ⟨planes c.card, K.mem c.card⟩)
      (Y := singlePart isDiskFamily_singleObj ⟨D, hD⟩) c.unionHom) ?_
    (fun j => (ne_none_iff_of_readHom (diskData_proj hA) _ j).2 (Option.some_ne_none _))
    K.one hone' hone (K.mult c.card) K.projIso (K.fullyFaithful c.card)
  refine isUniversalHom_of_isSymMonFunctor hA.2 (c.isCoCartesianEdge_unionHom_disk hD) _ ?_
  exact ((ConcreteCategory.congr_hom (congr_app (CellMap.toHom_ofHom 𝔸) (op ⦋1⦌)) _).symm.trans
    ((diskData 𝔸).toHom_app_edge (partEdge (X := ⟨planes c.card, K.mem c.card⟩)
      (Y := singlePart isDiskFamily_singleObj ⟨D, hD⟩) c.unionHom)))

end FactorizationHomology.Bridge

end
