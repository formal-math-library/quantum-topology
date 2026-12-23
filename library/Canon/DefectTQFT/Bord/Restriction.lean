/-
Parts of defect data.
-/
import Canon.Lemmas.FurtherTheory.DefectMap.Reflect

/-!
# Parts of defect data

Labels of defect data form defect data of their own if the spheres around them have no others.

## Main definitions

* `DefectTQFT.StratifiedComplex.Class.mapLabel f`: classes of complexes with other labels.
* `DefectTQFT.DefectData.restrict D hS`: the defect data with the labels in `S` alone.
-/

noncomputable section

universe u

namespace DefectTQFT

variable {n : ℕ}

namespace StratifiedComplex.Class

variable {L L' : Fin (n + 1) → Type u} (f : ∀ i, L i → L' i) {c : ℕ}

/-- The class of a complex with other labels. -/
def mapLabel : Class L c → Class L' c :=
  Quot.map (fun K => K.mapLabel f) fun _ _ h => h.mapLabel f

theorem mapLabel_reverse (K : Class L c) : K.reverse.mapLabel f = (K.mapLabel f).reverse := by
  obtain ⟨K⟩ := K
  exact congrArg Class.mk (StratifiedComplex.mapLabel_reverse f K)

variable {f}

/-- An injective change of labels keeps classes apart. -/
theorem mapLabel_injective (hf : ∀ i, (f i).Injective) :
    (mapLabel f : Class L c → Class L' c).Injective := by
  rintro ⟨K⟩ ⟨K'⟩ h
  exact class_mk_eq_mk_iff.2 (FurtherTheory.equivalent_of_mapLabel hf (class_mk_eq_mk_iff.1 h))

end StratifiedComplex.Class

open StratifiedComplex FurtherTheory

namespace DefectData

variable (D : DefectData.{u} n) {S : ∀ i, Set (D.Label i)}

/-- If the spheres `adj` with labels in `S` are those of `D`, they are decorated spheres. -/
theorem exists_isDefectSphere_of_subset {adj : ∀ i : Fin n, S i.castSucc → ℤˣ →
      Class (fun i => S i) (i + 1)}
    (h : ∀ i x ε, (adj i x ε).mapLabel (fun _ x => x.1) = D.adjacency i x.1 ε) (i : Fin n)
    (x : S i.castSucc) (ε : ℤˣ) : ∃ K : StratifiedComplex (fun i => S i) (i + 1),
      Class.mk K = adj i x ε ∧ IsDefectSphere adj (i := i) K := by
  have hval (i) : Function.Injective fun x : S i => x.1 := Subtype.val_injective
  obtain ⟨K, hK, hv, hs⟩ := D.exists_isDefectSphere i x ε
  obtain ⟨T, hT⟩ := (adj i x ε).exists_rep
  obtain ⟨e⟩ := class_mk_eq_mk_iff.1 (hK.trans ((h i x ε).symm.trans (congrArg _ hT.symm)))
  obtain ⟨R, rfl⟩ : ∃ R : StratifiedComplex (fun i => S i) (i + 1),
      R.mapLabel (fun _ x => x.1) = K := exists_mapLabel_eq fun s y hs => by
    obtain ⟨t, ht⟩ := e.exists_label_eq hs
    obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 ht
    exact ⟨z.2, rfl⟩
  refine ⟨R, (class_mk_eq_mk_iff.2 ⟨isoOfMapLabel hval e⟩).trans hT, fun v hR =>
    isModelledAt_of_mapLabel hval (fun i x ε K hK => (congrArg _ hK).trans (h i x ε))
      (hv v ((vertices_mapLabel _ R).superset hR)), ?_⟩
  rwa [underlying_mapLabel] at hs

variable (hS : ∀ (i : Fin n) (x : S i.castSucc),
  D.adjacency i x.1 1 ∈ Set.range (Class.mapLabel fun i (y : S i) => y.1))

/-- The class of spheres with labels in `S` that is the class around a label in `S`. -/
def restrictedAdjacency (i : Fin n) (x : S i.castSucc) (ε : ℤˣ) : Class (fun i => S i) (i + 1) :=
  (Equiv.ofInjective _ (Class.mapLabel_injective fun _ => Subtype.val_injective)).symm
    ⟨D.adjacency i x.1 ε, by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact hS i x
      · obtain ⟨K, hK⟩ := hS i x
        exact ⟨K.reverse, (Class.mapLabel_reverse _ K).trans
          ((congrArg _ hK).trans (D.adjacency_neg i x.1).symm)⟩⟩

theorem mapLabel_restrictedAdjacency (i : Fin n) (x : S i.castSucc) (ε : ℤˣ) :
    (D.restrictedAdjacency hS i x ε).mapLabel (fun _ x => x.1) = D.adjacency i x.1 ε :=
  Equiv.apply_ofInjective_symm _ _

/-- The defect data with the labels in `S` alone, if the spheres around these have no others. -/
def restrict : DefectData.{u} n where
  Label i := S i
  adjacency := D.restrictedAdjacency hS
  adjacency_neg i x := Class.mapLabel_injective (fun _ => Subtype.val_injective) (by
    rw [Class.mapLabel_reverse, mapLabel_restrictedAdjacency, mapLabel_restrictedAdjacency]
    exact D.adjacency_neg i x.1)
  exists_isDefectSphere := D.exists_isDefectSphere_of_subset (D.mapLabel_restrictedAdjacency hS)

end DefectData

end DefectTQFT

end
