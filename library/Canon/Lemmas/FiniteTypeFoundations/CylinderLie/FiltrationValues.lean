/-
Cylinders of C[k] have the values of the product below internal degree k.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.LinkingOne
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.SurgeryCylinder
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.BracketValue
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.ClassAlgebra
import Canon.FiniteTypeFoundations.CylinderLie.YFiltration

/-!
# The values on the Y-filtration of homology cylinders

All classes on a chain of `Y_k`-surgeries from the product are homology cylinders, so they lie in
its Y-equivalence class.  When each surgery moves a class in the `k`-th step of the filtration by
alternating sums, so does the chain, and the values of its ends agree below internal degree `k`.

## Main results

* `FiniteTypeFoundations.CylinderLie.exists_single_sub_mem_yFiltration`
* `FiniteTypeFoundations.CylinderLie.sub_mem_iFilter_of_step`
-/

open Matrix

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

variable {g k : ℕ}

/-- **Cylinders of `C[k]` differ from the product in step `k`**, if surgeries do. -/
theorem exists_single_sub_mem_yFiltration (hL : LinkingCalculus)
    (hstep : ∀ (a b : yGraphClass (idClass g)) {M N : Cobordism g g}, Quot.mk _ M = a.1.1 →
      Quot.mk _ N = b.1.1 → M.IsYkSurgery k N →
      Finsupp.single b 1 - Finsupp.single a 1 ∈ yFiltration (idClass g) k)
    {x : Cylinder g} (hx : x ∈ yTerm g k) :
    ∃ a b : yGraphClass (idClass g), a.1.1 = x.1 ∧ b.1.1 = (1 : Cylinder g).1 ∧
      Finsupp.single a 1 - Finsupp.single b 1 ∈ yFiltration (idClass g) k := by
  let cls : Cylinder g → yGraphClass (idClass g) := fun y =>
    ⟨lagClass y, (hL.classify (hL.identity g)).2
        (hasLinking_of_isHomologyCylinder y.2.choose_spec.1 y.2.choose_spec.2)⟩
  suffices key : ∀ a b : CobordismClass g g, YkEquivalent k a b →
      ∀ y z : Cylinder g, y.1 = a → z.1 = b →
        Finsupp.single (cls y) 1 - Finsupp.single (cls z) 1 ∈ yFiltration (idClass g) k from
    ⟨cls x, cls 1, rfl, rfl, key _ _ hx x 1 rfl rfl⟩
  intro a b hab
  induction hab with
  | rel a b h =>
    intro y z hy hz
    obtain ⟨M, N, hM, hN, hMN⟩ := h
    simpa using neg_mem (hstep (cls y) (cls z) (hM.trans hy.symm) (hN.trans hz.symm) hMN)
  | refl a =>
    intro y z hy hz
    obtain rfl : y = z := Subtype.ext (hy.trans hz.symm)
    simp
  | symm a b _ ih =>
    intro y z hy hz
    simpa using neg_mem (ih z y hz hy)
  | trans a c b hac _ ih ih' =>
    intro y z hy hz
    obtain ⟨N, rfl⟩ := Quot.exists_rep c
    obtain ⟨M, hM, hcyl⟩ := y.2
    have hN : N.IsHomologyCylinder :=
      YkEquivalent.isHomologyCylinder (k := k) (by rw [hM, hy]; exact hac) hcyl
    simpa using add_mem (ih y ⟨_, N, rfl, hN⟩ hy rfl) (ih' ⟨_, N, rfl, hN⟩ z rfl hz)

/-- **The values of cylinders of `C[k]` are those of the product below internal degree `k`**,
if surgeries factor through a pair and move classes in step `k`. -/
theorem sub_mem_iFilter_of_step {E₀ Y₀ : LagrangianClass 3 0} (hL : LinkingCalculus)
    (hfac : SurgeriesFactor E₀ Y₀)
    {Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3)}
    (hex : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ c : LagrangianClass g f, ∃ z : TsA ℚ g f, IsLMOValue Φ w v c.1 z)
    (huniq : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ (c : LagrangianClass g f) (z z' : TsA ℚ g f),
        IsLMOValue Φ w v c.1 z → IsLMOValue Φ w v c.1 z' → z = z')
    (hid : ∀ {g : ℕ} {w : NonAssocWord Unit}, w.length = g →
      IsLMOValue Φ w w (CobordismClass.mk (Cobordism.identity g)) (TsA.id ℚ g))
    (hcomp : ∀ {g h f : ℕ} {w x v : NonAssocWord Unit},
      w.length = g → x.length = h → v.length = f →
      ∀ (c : LagrangianClass g h) (d : LagrangianClass h f) (y : TsA ℚ g h) (z : TsA ℚ h f),
        IsLMOValue Φ w x c.1 y → IsLMOValue Φ x v d.1 z →
        IsLMOValue Φ w v (LagrangianClass.comp c d).1 (TsA.comp z y))
    (hlin : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ (c : LagrangianClass g f) (L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ) (z : TsA ℚ g f),
        c.HasLinking L → IsLMOValue Φ w v c.1 z →
        z.1 - JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L.map (Int.cast : ℤ → ℚ)) ∈
          JacobiSeries.iFilter ℚ _ 1)
    (hstep : ∀ (a b : yGraphClass (idClass g)) {M N : Cobordism g g}, Quot.mk _ M = a.1.1 →
      Quot.mk _ N = b.1.1 → M.IsYkSurgery k N →
      Finsupp.single b 1 - Finsupp.single a 1 ∈ yFiltration (idClass g) k)
    {x : Cylinder g} (hx : YEquivalent k x 1) {u v : TsA ℚ g g}
    (hu : IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) x.1 u)
    (hv : IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) (1 : Cylinder g).1 v) :
    u.1 - v.1 ∈ JacobiSeries.iFilter ℚ _ k := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_single_sub_mem_yFiltration hL hstep hx
  have hw : (leftBracketedWord g).length = g := length_word g
  choose z hz using fun c : yGraphClass (idClass g) => hex hw hw c.1
  have key := zMap_mem_iFilter hw hw hex huniq hid hcomp hfac
    (fun _ _ => hL.pairValues_sub_mem_iFilter hlin) hz k _ hab
  rw [← ha] at hu
  rw [← hb] at hv
  rw [huniq hw hw a.1 u (z a) hu (hz a), huniq hw hw b.1 v (z b) hv (hz b)]
  simpa [zMap, map_sub] using key

end FiniteTypeFoundations.CylinderLie

end
