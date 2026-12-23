import Canon.AlgebraicGeometry.Perverse.Semismall
import Mathlib.Topology.UnitInterval

namespace TransversalSliceWidening

open Topology Filter

/-- The Sierpiński space is contractible: `(t, p) ↦ p ∨ 0 < t` is a homotopy from the identity to
the constant map at `True`.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §4.2.1, prose, pdf p. 58 (the slice is contractible).
Catalogue: rt-con-transversal-slice. -/
theorem contractibleSpace_prop : ContractibleSpace Prop :=
  (contractible_iff_id_nullhomotopic Prop).mpr
    ⟨True, ⟨{ toFun := fun x => x.2 ∨ (0 : ℝ) < x.1
              continuous_toFun := continuous_Prop.mpr <|
                (continuous_Prop.mp continuous_snd).union
                  (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst))
              map_zero_left := fun p => by simp
              map_one_left := fun p => by simp }⟩⟩

/-- The transversal slice at the closed point `False` of the Sierpiński space to the point
stratum `S = {False}`: the neighbourhood and the slice are the whole space (its one open set
containing `False`), with the chart `p ↦ (False, p)`.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §4.2.1, prose, pdf p. 58.
Catalogue: rt-con-transversal-slice. -/
def sierpinskiSlice : TransversalSlice ({False} : Set Prop) (Set.mem_singleton False) where
  nbhd := Set.univ
  isOpen_nbhd := isOpen_univ
  mem_nbhd := trivial
  slice := Set.univ
  mem_slice := trivial
  slice_subset := subset_rfl
  slice_inter := Set.univ_inter _
  contractible := @Homeomorph.contractibleSpace _ _ _ _ contractibleSpace_prop
    (Homeomorph.Set.univ Prop)
  chart :=
    { toFun := fun p => (⟨False, rfl, trivial⟩, ⟨p.1, trivial⟩)
      invFun := fun q => ⟨q.2.1, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun q => Prod.ext (Subtype.ext q.1.2.1.symm) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  chart_symm_stratum := fun s => s.2.1.symm
  chart_symm_slice := fun _ => rfl

/-- The slice `sierpinskiSlice` is not degenerate: it has two points, `True` besides `False`.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §4.2.1, prose, pdf p. 58.
Catalogue: rt-con-transversal-slice. -/
theorem true_mem_sierpinskiSlice : True ∈ sierpinskiSlice.slice := trivial

/-- The dropped assumption fails: the Sierpiński space is not Hausdorff (every neighbourhood of
`False` is the whole space, so it meets every neighbourhood of `True`), while the analytic space
of a complex algebraic variety is Hausdorff.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §4.2.1, prose, pdf p. 58 (a Euclidean neighbourhood in a complex variety).
Catalogue: rt-con-transversal-slice. -/
theorem not_t2Space_prop : ¬ T2Space Prop := fun _ => by
  have h : Disjoint (𝓝 True) (𝓝 False) :=
    disjoint_nhds_nhds.mpr fun e : True = False => e ▸ trivial
  rw [nhds_true, nhds_false, disjoint_top] at h
  exact Filter.pure_neBot.ne h

end TransversalSliceWidening
