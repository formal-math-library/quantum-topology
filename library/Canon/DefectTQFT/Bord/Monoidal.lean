/-
The empty defect manifold and disjoint unions.
-/
import Canon.DefectTQFT.Bord.Bordism
import Canon.Lemmas.DefectTQFT.Bord.Disjoint

/-!
# Disjoint unions of decorated manifolds and bordisms

The vertex `v` of the first summand becomes `2 * v` and that of the second `2 * v + 1`.

## Main definitions

* `DefectTQFT.DefectObj.empty D`, `DefectTQFT.DefectObj.tensor M N`.
* `DefectTQFT.assocRename`, `DefectTQFT.swapRename`: the renamings of vertices that rebracket and
  exchange the summands.
* `DefectTQFT.Prebordism.tensor W V`.
* `DefectTQFT.Prebordism.renumber M N f`: the cylinder on `M` as a prebordism to a renaming `N`.
-/

noncomputable section

open Finset

namespace DefectTQFT

universe u

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n}

theorem injOn_two_mul (s : Set ℕ) : Set.InjOn (fun v => 2 * v) s := fun a _ b _ h => by
  simp only at h; omega

theorem injOn_two_mul_add_one (s : Set ℕ) : Set.InjOn (fun v => 2 * v + 1) s := fun a _ b _ h => by
  simp only at h; omega

theorem disjoint_map_two {c : ℕ} {L : Fin (n + 1) → Type u} (P Q : StratifiedComplex L c) :
    Disjoint (P.map (2 * ·)).vertices (Q.map (2 * · + 1)).vertices := by
  rw [vertices_map (injOn_two_mul _), vertices_map (injOn_two_mul_add_one _)]
  refine Set.disjoint_left.2 fun p ⟨a, _, ha⟩ ⟨b, _, hb⟩ => ?_
  simp only at ha hb
  omega

/-- The vertices of `(M ⊔ N) ⊔ P` as those of `M ⊔ (N ⊔ P)`. -/
def assocRename (x : ℕ) : ℕ :=
  if x % 4 = 0 then x / 2 else if x % 4 = 2 then x - 1 else 2 * x + 1

/-- The vertices of `M ⊔ (N ⊔ P)` as those of `(M ⊔ N) ⊔ P`. -/
def assocRenameInv (x : ℕ) : ℕ :=
  if x % 2 = 0 then 2 * x else if x % 4 = 1 then x + 1 else x / 2

/-- The vertices of `M ⊔ N` as those of `N ⊔ M`. -/
def swapRename (x : ℕ) : ℕ := if x % 2 = 0 then x + 1 else x - 1

namespace DefectObj

variable (D) in
/-- The empty decorated manifold. -/
protected def empty : DefectObj D where
  complex := StratifiedComplex.empty D.Label 1
  isModelled _ hv := absurd hv (by simp [StratifiedComplex.vertices, StratifiedComplex.faces,
    StratifiedComplex.empty])

/-- The disjoint union of two decorated manifolds.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.8
Convention: the vertices `v` of the first summand become `2 * v` and `w` of the second `2 * w + 1`. -/
def tensor (M N : DefectObj D) : DefectObj D where
  complex := (M.complex.map (2 * ·)).union (N.complex.map (2 * · + 1))
  isModelled := by
    refine isModelledAt_union_of_disjoint (fun p hp => ?_) (fun p hp => ?_) (disjoint_map_two _ _)
    · rw [vertices_map (injOn_two_mul _)] at hp
      obtain ⟨v, hv, rfl⟩ := hp
      exact (M.isModelled v hv).map (injOn_two_mul _) hv
    · rw [vertices_map (injOn_two_mul_add_one _)] at hp
      obtain ⟨v, hv, rfl⟩ := hp
      exact (N.isModelled v hv).map (injOn_two_mul_add_one _) hv

end DefectObj

namespace Prebordism

variable {M M' N N' : DefectObj D}

/-- Disjoint union of representatives of bordisms, with the ends of the disjoint unions: the
complexes are placed side by side, each end parametrised on the two summands by the two given
parametrisations.
Of two bordisms it is again a bordism, `DefectBordism.tensor`, and the product of two morphisms of
`DefectObj.monoidalCategory` is the class of this union.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.8
Convention: the step on representatives. It reads only a bordism's data (complex, two end parametrisations), so is defined without the bordism conditions, which it preserves; classes are taken in DefectObj.category. The vertices `v` of the first summand become `2 * v` and `w` of the second `2 * w + 1`. -/
def tensor (W : Prebordism M N) (V : Prebordism M' N') :
    Prebordism (M.tensor M') (N.tensor N') :=
  .mk ((W.complex.map (2 * ·)).union (V.complex.map (2 * · + 1)))
    (fun v => if v % 2 = 0 then 2 * W.inMap (v / 2) else 2 * V.inMap (v / 2) + 1)
    fun v => if v % 2 = 0 then 2 * W.outMap (v / 2) else 2 * V.outMap (v / 2) + 1

/-- The cylinder on `M` with its outgoing end read on `N`, whose vertices are those of `M` after
the renaming `f`, meant to be injective on them. -/
def renumber (M N : DefectObj D) (f : ℕ → ℕ) : Prebordism M N :=
  .mk (prism M.complex) (fun v => 3 * v)
    fun w => 3 * Function.invFunOn f M.complex.vertices w + 2

end Prebordism

end DefectTQFT

end
