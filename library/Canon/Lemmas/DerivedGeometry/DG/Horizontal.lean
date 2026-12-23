import Canon.DerivedGeometry.DG.Connection
import Canon.Lemmas.DerivedGeometry.DG.SemifreeMultilinear

/-!
# Horizontality is known on generators

A map of tuples of semifree modules that commutes with connections on the tuples of generators
commutes with them: the defect is linear over the algebra in each input.

## Main results

* `DerivedGeometry.ConnectionTuples.isHorizontal_of_generators`.
-/

universe u

open CategoryTheory DerivedGeometry.Koszul

namespace DerivedGeometry.ConnectionTuples

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {δ : DGDerivation R} {p : ℕ}
  {M : Fin p → ConnectionModule δ} {N : DGModule R.obj} {D : N.carrier →+ N.carrier}
  {S : Finset (Fin p)} {f : (∀ a, ((M a).toSemifree.toDGModule).Homog) → N.carrier}

variable (M D S) in
/-- An operator applied to the values minus the values with the connection applied to one
input. -/
noncomputable def horizontalDefect
    (f : (∀ a, ((M a).toSemifree.toDGModule).Homog) → N.carrier)
    (x : ∀ a, ((M a).toSemifree.toDGModule).Homog) : N.carrier :=
  D (f x) - ∑ a ∈ S, f (DGModule.slot x a ((M a).derive (x a)))

lemma degree_slot_derive (x : ∀ a, ((M a).toSemifree.toDGModule).Homog) (a b : Fin p) :
    (DGModule.slot x a ((M a).derive (x a)) b).degree = (x b).degree := by
  rcases eq_or_ne b a with rfl | h
  · simp [ConnectionModule.derive]
  · simp [h]

/-- For an operator of degree zero with the Leibniz rule the defect is linear over the algebra in
each input. -/
theorem isGradedMultilinear_horizontalDefect
    (hDmem : ∀ {n : ℤ} {u : N.carrier}, u ∈ N.deg n → D u ∈ N.deg n)
    (hDsmul : ∀ (r : R.obj.carrier) (u : N.carrier),
      D (r • u) = δ.toLinearMap r • u + r • D u)
    (hf : IsGradedMultilinear (𝟙 R.obj) (fun a => ((M a).toSemifree).toDGModule) S N 0 0 f) :
    IsGradedMultilinear (𝟙 R.obj) (fun a => ((M a).toSemifree).toDGModule) S N 0 0
      (horizontalDefect M D S f) := by
  classical
  refine ⟨fun x => ?_, fun {x y} h => ?_, fun {a} ha x n u v hu hv => ?_,
    fun {a} ha x e r hr => ?_⟩
  · refine sub_mem (hDmem (hf.mem x)) (sum_mem fun a _ => ?_)
    have h := hf.mem (DGModule.slot x a ((M a).derive (x a)))
    simp only [degree_slot_derive] at h
    exact h
  · refine congrArg₂ (· - ·) (congrArg _ (hf.congr h)) (Finset.sum_congr rfl fun a ha => ?_)
    refine hf.congr fun b hb => ?_
    rcases eq_or_ne b a with rfl | hba
    · simp [h b hb]
    · simp [hba, h b hb]
  · simp only [horizontalDefect]
    rw [show f _ = _ from hf.map_add ha x u v hu hv, _root_.map_add, sub_add_sub_comm,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    rcases eq_or_ne b a with rfl | hba
    · simp only [DGModule.slot, Function.update_self, Function.update_idem]
      have hbd : (M b).derive ⟨n, u + v, add_mem hu hv⟩ =
          ⟨n, (M b).del u + (M b).del v,
            add_mem ((M b).del_mem hu) ((M b).del_mem hv)⟩ :=
        DGModule.Homog.ext rfl ((M b).del.map_add u v)
      rw [hbd]
      exact hf.map_add hb x _ _ ((M b).del_mem hu) ((M b).del_mem hv)
    · simp only [DGModule.slot, Function.update_of_ne hba, Function.update_comm hba.symm]
      exact hf.map_add ha _ u v hu hv
  · set s : ℤ := ((e * (before S a (fun b => (x b).degree) + 0)).negOnePow : ℤ)
    have hrw : ∀ (r : R.obj.carrier), (𝟙 R.obj : R.obj ⟶ R.obj).toAlgHom r = r := fun _ => rfl
    have key : ∀ b ∈ S,
        f (DGModule.slot (DGModule.slot x a ((x a).smul r hr)) b
          ((M b).derive (DGModule.slot x a ((x a).smul r hr) b))) =
        s • (r • f (DGModule.slot x b ((M b).derive (x b)))) +
          if b = a then s • (δ.toLinearMap r • f x) else 0 := by
      intro b hb
      rcases eq_or_ne b a with rfl | hba
      · simp only [DGModule.slot, Function.update_self, Function.update_idem, if_true]
        have hm1 : δ.toLinearMap r • (x b).val ∈
            ((M b).toSemifree.toDGModule).deg (e + (x b).degree) :=
          DGModule.smul_mem _ (δ.map_mem hr) (x b).mem
        have hm2 : r • (M b).del (x b).val ∈
            ((M b).toSemifree.toDGModule).deg (e + (x b).degree) :=
          DGModule.smul_mem _ hr ((M b).del_mem (x b).mem)
        have e1 : (M b).derive ((x b).smul r hr) =
            ⟨e + (x b).degree, δ.toLinearMap r • (x b).val + r • (M b).del (x b).val,
              add_mem hm1 hm2⟩ :=
          DGModule.Homog.ext rfl ((M b).del_smul r (x b).val)
        rw [e1]
        refine (hf.map_add hb x _ _ hm1 hm2).trans ?_
        rw [add_comm]
        refine congrArg₂ (· + ·) ?_ ?_
        · have h := hf.map_smul hb (DGModule.slot x b ((M b).derive (x b))) r hr
          rw [funext (degree_slot_derive (M := M) x b)] at h
          simp only [DGModule.slot, Function.update_self, Function.update_idem, hrw] at h
          exact h
        · have h := hf.map_smul hb x (δ.toLinearMap r) (δ.map_mem hr)
          simp only [hrw] at h
          exact h
      · rw [if_neg hba, add_zero]
        simp only [DGModule.slot, Function.update_of_ne hba, Function.update_comm hba.symm]
        have h := hf.map_smul ha (DGModule.slot x b ((M b).derive (x b))) r hr
        rw [funext (degree_slot_derive (M := M) x b)] at h
        simp only [DGModule.slot, Function.update_of_ne hba.symm, hrw] at h
        exact h
    show D (f _) - _ = _
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_ite_eq' S a, if_pos ha,
      show f _ = _ from hf.map_smul ha x r hr, hrw, map_zsmul, hDsmul,
      ← Finset.smul_sum, ← Finset.smul_sum, horizontalDefect]
    simp only [smul_add, smul_sub]
    abel

/-- A map that is horizontal on tuples of generators is horizontal. -/
theorem isHorizontal_of_generators {X Y : ConnectionTuples δ} (F : X.toSemifree ⟶ Y.toSemifree)
    (h : ∀ (j : Fin Y.index.card)
      (i : Gens (fun a => (X.obj a).toSemifree) (fibre F.1.indexHom j)),
      (Y.obj j).del ((F.1.maps j).toFun (genTuple i)) = ∑ a ∈ fibre F.1.indexHom j,
        (F.1.maps j).toFun (DGModule.slot (genTuple i) a ((X.obj a).derive (genTuple i a)))) :
    IsHorizontal F := fun j x => by
  have hf : IsGradedMultilinear (𝟙 R.obj) (fun a => ((X.obj a).toSemifree).toDGModule)
      (fibre F.1.indexHom j) ((Y.obj j).toSemifree).toDGModule 0 0 (F.1.maps j).toFun := by
    have hφ : F.1.algHom.hom = 𝟙 R.obj := congrArg InducedCategory.Hom.hom F.2
    exact hφ ▸ (F.1.maps j).isGradedMultilinear
  exact sub_eq_zero.1 ((isGradedMultilinear_horizontalDefect (M := X.obj) (D := (Y.obj j).del)
    (Y.obj j).del_mem (Y.obj j).del_smul hf).eq_zero (fun i => sub_eq_zero.2 (h j i)) x)

end DerivedGeometry.ConnectionTuples
