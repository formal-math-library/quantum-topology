import Canon.Lemmas.DerivedGeometry.DG.GradedMultilinearComp

/-!
# Base change of multilinear maps of semifree dg modules

A multilinear map between semifree modules over a map `φ : A → B` of algebras extends in one way
along a commutative square `a ≫ φ' = φ ≫ b` to the base changes of the modules, commuting with
the maps `m ↦ 1 ⊗ m`.

## Main results

* `DerivedGeometry.exists_baseChangeMultilinearMap`: the extension.
* `DerivedGeometry.multilinearMap_baseChange_ext`: it is determined by that property.
-/

universe u v

open CategoryTheory DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type v} [CommRing k] {A B A' B' : CommDGAlgCat.{u} k} {p : ℕ}
  (M : Fin p → SemifreeModule A.obj) {S : Finset (Fin p)} {N : SemifreeModule B.obj}
  (a : A.obj ⟶ A'.obj) (b : B.obj ⟶ B'.obj)

/-- A tuple of homogeneous elements of semifree modules, in their base changes. -/
noncomputable abbrev baseChangeElements (x : ∀ i, ((M i).toDGModule).Homog) :
    ∀ i, (((M i).baseChange a).toDGModule).Homog :=
  mapTuple (M := fun i => ((M i).baseChange a).toDGModule) (M' := fun i => (M i).toDGModule)
    (fun i => (M i).toBaseChange a) (fun i => (M i).toBaseChange_mem a) x

/-- Base change sends tuples of generators to tuples of generators. -/
lemma baseChangeElements_genTuple (i : Gens M S) :
    baseChangeElements M a (genTuple i) =
      genTuple (M := fun j => (M j).baseChange a) (S := S) i := by
  funext c
  by_cases h : c ∈ S
  · rw [genTuple_of_mem (M := fun j => (M j).baseChange a) i h]
    refine DGModule.Homog.ext ?_ ?_
    · change (genTuple i c).degree = _
      rw [genTuple_of_mem i h]
      rfl
    change (M c).toBaseChange a (genTuple i c).val = _
    rw [genTuple_of_mem i h]
    change Finsupp.mapRange.addMonoidHom a.toAlgHom.toRingHom.toAddMonoidHom
        (Finsupp.single (i ⟨c, h⟩) 1) = Finsupp.single (i ⟨c, h⟩) 1
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
    exact congrArg _ (map_one a.toAlgHom)
  · rw [genTuple_of_notMem (M := fun j => (M j).baseChange a) i h]
    refine DGModule.Homog.ext ?_ ?_
    · change (genTuple i c).degree = 0
      rw [genTuple_of_notMem i h]
    · change (M c).toBaseChange a (genTuple i c).val = 0
      rw [genTuple_of_notMem i h]
      exact _root_.map_zero _

variable {a b} {φ : A.obj ⟶ B.obj} {φ' : A'.obj ⟶ B'.obj}

/-- Two maps out of base changes that agree on the elements `1 ⊗ m` are equal. -/
theorem multilinearMap_baseChange_ext {N' : DGModule B'.obj}
    {f g : MultilinearMap φ' (fun i => ((M i).baseChange a).toDGModule) S N'}
    (h : ∀ x, f.toFun (baseChangeElements M a x) = g.toFun (baseChangeElements M a x)) : f = g :=
  multilinearMap_ext_gen fun i => by
    rw [← baseChangeElements_genTuple M a i]
    exact h _

variable (hsq : a ≫ φ' = φ ≫ b)

include hsq in
/-- A multilinear map extends to the base changes along a commutative square of algebras. -/
theorem exists_baseChangeMultilinearMap
    (F : MultilinearMap φ (fun i => (M i).toDGModule) S N.toDGModule) :
    ∃ G : MultilinearMap φ' (fun i => ((M i).baseChange a).toDGModule) S
        (N.baseChange b).toDGModule,
      ∀ x, G.toFun (baseChangeElements M a x) = N.toBaseChange b (F.toFun x) := by
  have hpost : IsGradedMultilinear (φ ≫ b) (fun i => (M i).toDGModule) S
      (N.baseChange b).toDGModule 0 0 fun x => N.toBaseChange b (F.toFun x) :=
    F.isGradedMultilinear.postcomp (N' := (N.baseChange b).toDGModule) (N.toBaseChange b)
      (N.toBaseChange_mem b) (N.toBaseChange_smul b)
  have agree : ∀ (f : (∀ i, (((M i).baseChange a).toDGModule).Homog) →
      (N.baseChange b).toDGModule.carrier),
      IsGradedMultilinear φ' (fun i => ((M i).baseChange a).toDGModule) S
        (N.baseChange b).toDGModule 0 0 f →
      (∀ i : Gens M S, f (genTuple (M := fun j => (M j).baseChange a) (S := S) i) =
        N.toBaseChange b (F.toFun (genTuple i))) →
      ∀ x, f (baseChangeElements M a x) = N.toBaseChange b (F.toFun x) := by
    intro f hf hfw x
    have hpre : IsGradedMultilinear (a ≫ φ') (fun i => (M i).toDGModule) S
        (N.baseChange b).toDGModule 0 0 fun x => f (baseChangeElements M a x) :=
      hf.precomp (χ := a) (M' := fun i => (M i).toDGModule)
        (fun i => show ((M i).toDGModule).carrier →+ ((M i).baseChange a).toDGModule.carrier from
          (M i).toBaseChange a) (fun i => (M i).toBaseChange_mem a)
        fun i => (M i).toBaseChange_smul a
    rw [hsq] at hpre
    exact sub_eq_zero.1 ((hpre.sub hpost).eq_zero (fun i => sub_eq_zero.2
      ((congrArg f (baseChangeElements_genTuple M a i)).trans (hfw i))) x)
  obtain ⟨G, hG⟩ := exists_multilinearMap (M := fun j => (M j).baseChange a) φ' S
    (N.baseChange b).toDGModule (fun i => N.toBaseChange b (F.toFun (genTuple (M := M) i)))
    (fun i => by
      have h := hpost.mem (genTuple (M := M) i)
      have e := (congrArg (· + (0 : ℤ)) (sum_degree_genTuple (M := M) (S := S) i)).trans (add_zero _)
      exact (congrArg (fun z => N.toBaseChange b (F.toFun (genTuple (M := M) i)) ∈
        (N.baseChange b).toDGModule.deg z) e).mp h)
    (fun f hf hfw i => by
      refine (N.toBaseChange_d b _).symm.trans ?_
      refine ((congrArg (N.toBaseChange b) (F.d_apply' _)).trans
        (_root_.map_sum (N.toBaseChange b) _ _)).trans (Finset.sum_congr rfl fun c _ => ?_)
      refine (map_zsmul (N.toBaseChange b) _ _).trans ?_
      have hgen := baseChangeElements_genTuple M a i
      refine congrArg₂ (fun (z : ℤ) (v : (N.baseChange b).toDGModule.carrier) => z • v) ?_ ?_
      · exact congrArg (fun e => ((before S c e).negOnePow : ℤ))
          (funext fun e => congrArg DGModule.Homog.degree (congrFun hgen e))
      · refine (agree f hf hfw _).symm.trans (congrArg f ((mapTuple_slot _ _ _ c _).trans ?_))
        refine congrArg₂ (fun T z => DGModule.slot T c z) hgen ?_
        refine (DGModule.Homog.ext ?_ ?_).trans
          (congrArg DGModule.Homog.boundary (congrFun hgen c))
        · rfl
        · exact (M c).toBaseChange_d a _)
  exact ⟨G, agree G.toFun G.isGradedMultilinear hG⟩

end DerivedGeometry
