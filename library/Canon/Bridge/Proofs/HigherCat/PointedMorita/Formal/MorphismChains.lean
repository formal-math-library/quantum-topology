import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.CompanionBlock

/-!
# The chains of the adjunction of a morphism

For `M : A → B` with duals at both ends, a partner `σM` and squares under and over the pairings,
the candidate left adjoint is the composite of `B ⊗ c₁`, `B ⊗ σM ⊗ A` and `e₁ ⊗ A`.  Its chains
beside `M` are restrictions of a few simplices glued from tensor products of `M`, a composite `N`
of `c₁` and `σM ⊗ M`, and a composite `J` of `B ⊗ σM` and `e₁`.

## Main definitions and results

* `HigherCat.PointedMorita.MorphismDuals`: the data of a morphism.
* `HigherCat.PointedMorita.MorphismDuals.Chains`: the simplices, with
  `HigherCat.PointedMorita.MorphismDuals.nonempty_chains`.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

variable {C : SquareCalculus.{u}} {P : PathClass C} {A B : C.Ob 0}

/-- A morphism `M : A → B` with a partner and squares over and under the pairings of the ends
whose snakes are identities. -/
structure MorphismDuals (DA : ObjectDuals P A) (DB : ObjectDuals P B) (M σM : C.Ob 1)
    (S T : C.Mor 1) : Prop where
  M₀ : C.res (vtx ![0]) M = A
  M₁ : C.res (vtx ![1]) M = B
  σM₀ : C.res (vtx ![0]) σM = DA.σB
  σM₁ : C.res (vtx ![1]) σM = DB.σB
  src_S : C.src S = C.ten M σM
  tgt_S : C.tgt S = C.unit 1
  S₀ : C.resM (vtx ![0]) S = DA.e
  S₁ : C.resM (vtx ![1]) S = DB.e
  src_T : C.src T = C.unit 1
  tgt_T : C.tgt T = C.ten σM M
  T₀ : C.resM (vtx ![0]) T = DA.c
  T₁ : C.resM (vtx ![1]) T = DB.c
  snake : ∀ h, C.comp (C.tenM (C.one M) T) (C.tenM S (C.one M)) h = C.one M
  snake' : ∀ h, C.comp (C.tenM T (C.one σM)) (C.tenM (C.one σM) S) h = C.one σM

namespace MorphismDuals

open SquareData

variable {DA : ObjectDuals P A} {DB : ObjectDuals P B} {M σM : C.Ob 1} {S T : C.Mor 1}

/-- The composites `N` and `J`, and the chains from `A` to the second copy of `B` through the
staircases. -/
structure Chains (DA : ObjectDuals P A) (DB : ObjectDuals P B) (M σM : C.Ob 1) : Type u where
  /-- A composite of `c₁` and the staircase of `σM ⊗ M`. -/
  N : C.Ob 3
  /-- A composite of `B ⊗ σM` and `e₁`. -/
  J : C.Ob 2
  /-- The chain with the square on `B ⊗ σB ⊗ M` late. -/
  WBz : C.Ob 5
  /-- The chain of `M`, the adjoint and `M`. -/
  WB : C.Ob 5
  /-- The chain with `c₁` before `M`, the square on `B ⊗ σB ⊗ M` late. -/
  WAz : C.Ob 5
  /-- The chain with `c₁` before `M`. -/
  WA : C.Ob 5
  N₀₁ : C.res (vtx ![0, 1]) N = DA.c₁
  N₁₂₃ : C.res (vtx ![1, 2, 3]) N =
    C.ten (C.res (vtx ![0, 1, 1]) σM) (C.res (vtx ![0, 0, 1]) M)
  J₀₁ : C.res (vtx ![0, 1]) J = C.ten (C.deg 1 B) σM
  J₁₂ : C.res (vtx ![1, 2]) J = DB.e₁
  WBz_front : C.res (vtx ![0, 1, 2, 3, 4]) WBz =
    C.ten (C.res (vtx ![0, 1, 1, 1, 1]) M) (C.res (vtx ![0, 0, 1, 2, 3]) N)
  WBz_back : C.res (vtx ![2, 3, 4, 5]) WBz =
    C.ten (C.res (vtx ![0, 1, 1, 2]) J) (C.res (vtx ![0, 0, 1, 1]) M)
  WB_front : C.res (vtx ![0, 1, 2, 3, 5]) WB = C.res (vtx ![0, 1, 2, 3, 5]) WBz
  WB_back : C.res (vtx ![2, 3, 4, 5]) WB =
    C.ten (C.res (vtx ![0, 1, 2, 2]) J) (C.res (vtx ![0, 0, 0, 1]) M)
  WAz_back : C.res (vtx ![0, 2, 3, 4, 5]) WAz = C.res (vtx ![0, 2, 3, 4, 5]) WBz
  WAz_front : C.res (vtx ![0, 1, 2, 3, 4]) WAz =
    C.ten (C.res (vtx ![0, 0, 1, 1, 1]) M) (C.res (vtx ![0, 1, 1, 2, 3]) N)
  WA_front : C.res (vtx ![0, 1, 2, 3, 5]) WA = C.res (vtx ![0, 1, 2, 3, 5]) WAz
  WA_back : C.res (vtx ![0, 2, 3, 4, 5]) WA = C.res (vtx ![0, 2, 3, 4, 5]) WB

/-- An edge and a triangle in a tetrahedron. -/
theorem isCover_three_back :
    IsCover (n := 3) (vtx (m := 1) ![0, 1]) (vtx (m := 2) ![1, 2, 3]) (vtx (m := 0) ![1])
      (vtx (m := 0) ![0]) :=
  isCover_interval' 1 0 2 rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)

/-- A 4-face and a tetrahedron along a triangle in a 5-simplex. -/
theorem isCover_five_overlap :
    IsCover (n := 5) (vtx (m := 4) ![0, 1, 2, 3, 4]) (vtx (m := 3) ![2, 3, 4, 5])
      (vtx (m := 2) ![2, 3, 4]) (vtx (m := 2) ![0, 1, 2]) :=
  isCover_interval' 2 2 1 rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)

/-- The fourth inner vertex of a 5-simplex, with the opposite face. -/
theorem isCover_five_insert :
    IsCover (n := 5) (vtx (m := 4) ![0, 1, 2, 3, 5]) (vtx (m := 2) ![3, 4, 5])
      (vtx (m := 1) ![3, 4]) (vtx (m := 1) ![0, 2]) := by
  have h := IsCover.insert (3 : Fin 4)
  convert h using 1 <;> decide

/-- The first inner vertex of a 5-simplex, with the opposite face. -/
theorem isCover_five_insert_first :
    IsCover (n := 5) (vtx (m := 4) ![0, 2, 3, 4, 5]) (vtx (m := 2) ![0, 1, 2])
      (vtx (m := 1) ![0, 1]) (vtx (m := 1) ![0, 2]) := by
  have h := IsCover.insert (0 : Fin 4)
  convert h using 1 <;> decide

/-- The second inner vertex of a tetrahedron, with the opposite face. -/
theorem isCover_three_second :
    IsCover (n := 3) (vtx (m := 2) ![0, 1, 3]) (vtx (m := 2) ![1, 2, 3]) (vtx (m := 1) ![1, 2])
      (vtx (m := 1) ![0, 2]) := by
  have h := IsCover.insert (1 : Fin 2)
  convert h using 1 <;> decide

/-- A 4-face of a 5-simplex and the tetrahedron at its last vertices. -/
theorem isCover_five_back :
    IsCover (n := 5) (vtx (m := 4) ![0, 1, 2, 3, 5]) (vtx (m := 3) ![2, 3, 4, 5])
      (vtx (m := 2) ![2, 3, 4]) (vtx (m := 2) ![0, 1, 3]) :=
  isCover_five_insert.cancel isCover_three_second (by decide) (by decide) (by decide) (by decide)

/-- The first inner vertex of a 4-simplex, with the opposite face. -/
theorem isCover_four_first :
    IsCover (n := 4) (vtx (m := 3) ![0, 2, 3, 4]) (vtx (m := 2) ![0, 1, 2]) (vtx (m := 1) ![0, 1])
      (vtx (m := 1) ![0, 2]) := by
  have h := IsCover.insert (0 : Fin 3)
  convert h using 1 <;> decide

/-- The faces of a 5-simplex opposite to the first inner and to the last vertex. -/
theorem isCover_five_first :
    IsCover (n := 5) (vtx (m := 4) ![0, 2, 3, 4, 5]) (vtx (m := 4) ![0, 1, 2, 3, 4])
      (vtx (m := 3) ![0, 1, 2, 3]) (vtx (m := 3) ![0, 2, 3, 4]) :=
  isCover_five_insert_first.cancel isCover_four_first (by decide) (by decide) (by decide)
    (by decide)

/-- The third inner vertex of a 4-simplex, with the opposite face. -/
theorem isCover_four_last :
    IsCover (n := 4) (vtx (m := 3) ![0, 1, 2, 4]) (vtx (m := 2) ![2, 3, 4]) (vtx (m := 1) ![2, 3])
      (vtx (m := 1) ![0, 2]) := by
  have h := IsCover.insert (2 : Fin 3)
  convert h using 1 <;> decide

/-- The faces of a 5-simplex opposite to two inner vertices. -/
theorem isCover_five_inner :
    IsCover (n := 5) (vtx (m := 4) ![0, 1, 2, 3, 5]) (vtx (m := 4) ![0, 2, 3, 4, 5])
      (vtx (m := 3) ![0, 2, 3, 4]) (vtx (m := 3) ![0, 1, 2, 4]) :=
  isCover_five_insert.cancel isCover_four_last (by decide) (by decide) (by decide) (by decide)

/-- The chains exist. -/
theorem nonempty_chains (h : MorphismDuals DA DB M σM S T) : Nonempty (Chains DA DB M σM) := by
  obtain ⟨N, N₁, N₂⟩ := C.exists_glue isCover_three_back DA.c₁
    (C.ten (C.res (vtx ![0, 1, 1]) σM) (C.res (vtx ![0, 0, 1]) M)) (by
      rw [DA.res_one_c₁, C.res_ten, C.res_res_eq _ _ (show _ = vtx ![0] by decide),
        C.res_res_eq _ _ (show _ = vtx ![0] by decide), h.σM₀, h.M₀])
  obtain ⟨J, J₁, J₂⟩ := C.exists_glue isCover_two (C.ten (C.deg 1 B) σM) DB.e₁ (by
    rw [DB.res_zero_e₁, C.res_ten, C.res_deg, C.deg_zero, h.σM₁])
  have eJ : C.res (vtx ![0, 1, 2]) (C.ten (C.res (vtx ![0, 1, 1, 2]) J)
      (C.res (vtx ![0, 0, 1, 1]) M)) = C.res (vtx ![2, 3, 4]) (C.ten
        (C.res (vtx ![0, 1, 1, 1, 1]) M) (C.res (vtx ![0, 0, 1, 2, 3]) N)) := by
    simp only [C.res_ten, C.res_res, vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val]
    rw [C.res_eq_deg (vtx ![1, 1, 1]) (vtx ![1]) (by decide) M, h.M₁, N₂, ← C.ten_assoc,
      ← C.res_res_eq (vtx ![0, 1, 1]) (vtx ![0, 1]) (φ := vtx ![0, 1, 1]) (by decide) J, J₁,
      C.res_ten, C.res_deg]
  obtain ⟨WBz, Wz₁, Wz₂⟩ := C.exists_glue isCover_five_overlap
    (C.ten (C.res (vtx ![0, 1, 1, 1, 1]) M) (C.res (vtx ![0, 0, 1, 2, 3]) N))
    (C.ten (C.res (vtx ![0, 1, 1, 2]) J) (C.res (vtx ![0, 0, 1, 1]) M)) eJ.symm
  obtain ⟨WB, W₁, W₂⟩ := C.exists_glue isCover_five_back (C.res (vtx ![0, 1, 2, 3, 5]) WBz)
    (C.ten (C.res (vtx ![0, 1, 2, 2]) J) (C.res (vtx ![0, 0, 0, 1]) M)) (by
      rw [C.res_res_eq _ _ (show _ = vtx ![0, 1, 3] ≫ vtx ![2, 3, 4, 5] by decide), ← C.res_res,
        Wz₂]
      simp only [C.res_ten, C.res_res, vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val])
  obtain ⟨WAz, Az₁, Az₂⟩ := C.exists_glue isCover_five_first (C.res (vtx ![0, 2, 3, 4, 5]) WBz)
    (C.ten (C.res (vtx ![0, 0, 1, 1, 1]) M) (C.res (vtx ![0, 1, 1, 2, 3]) N)) (by
      rw [C.res_res_eq _ _ (show _ = vtx ![0, 2, 3, 4] ≫ vtx ![0, 1, 2, 3, 4] by decide),
        ← C.res_res, Wz₁]
      simp only [C.res_ten, C.res_res, vtx_comp_vtx, comp_vecCons, comp_vecEmpty, Matrix.cons_val])
  obtain ⟨WA, A₁, A₂⟩ := C.exists_glue isCover_five_inner (C.res (vtx ![0, 1, 2, 3, 5]) WAz)
    (C.res (vtx ![0, 2, 3, 4, 5]) WB) (by
      rw [C.res_res_eq _ _ (show _ = vtx ![0, 1, 2, 4] ≫ vtx ![0, 2, 3, 4, 5] by decide),
        ← C.res_res, Az₁, C.res_res_eq _ _ (show _ = vtx ![0, 2, 3, 5] by decide) WBz,
        C.res_res_eq _ _ (show _ = vtx ![0, 2, 3, 5] by decide) WB,
        ← C.res_res_eq _ _ (show vtx ![0, 2, 3, 4] ≫ vtx ![0, 1, 2, 3, 5] = vtx ![0, 2, 3, 5] by
          decide) WB, W₁, C.res_res_eq _ _ (show _ = vtx ![0, 2, 3, 5] by decide) WBz])
  exact ⟨⟨N, J, WBz, WB, WAz, WA, N₁, N₂, J₁, J₂, Wz₁, Wz₂, W₁, W₂, Az₁, Az₂, A₁, A₂⟩⟩

end MorphismDuals

end HigherCat.PointedMorita
