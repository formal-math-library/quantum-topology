import Canon.AlgebraicTopology.TQFT.Defect.GradedTuraevViro.StateSum

namespace GradedTuraevViroStateSumTrial

open GradedTuraevViro

/-- The standing `SurfaceSkeleton` admits a skeleton over `ℤˣ` with one vertex, one line labelled
`-1` and loop word `[(line, +)]`: the product `(-1)^{+1} = -1 ≠ 1` breaks condition (4.7)
`ℓ(r₁)^{ε₁} ⋯ ℓ(r_m)^{ε_m} = 1` at that vertex.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3, eq. (4.7).
Catalogue: qt-con-vector-space-hc-assigned-to-a-boundary-component-from-its-ve. -/
theorem exists_surfaceSkeleton_word_not_mem_groupWords :
    ∃ S : SurfaceSkeleton ℤˣ, ∃ ν : S.Vertex,
      (((S.word ν).map fun a => (S.label a.1, cond a.2 (1 : ℤˣ) (-1)) : List _) : Cycle _) ∉
        DefectData₃.groupWords ℤˣ := by
  refine ⟨SurfaceSkeleton.mk Unit Unit 1 (fun _ => -1) (fun _ => [((), true)]), (), ?_⟩
  rintro ⟨-, l, hl, hp⟩
  rw [((Cycle.coe_eq_coe.1 hl).perm.map _).prod_eq] at hp
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, cond_true,
    Units.val_one, zpow_one, mul_one] at hp
  exact absurd hp (by decide)

end GradedTuraevViroStateSumTrial
