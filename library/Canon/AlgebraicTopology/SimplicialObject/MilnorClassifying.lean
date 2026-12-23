import Mathlib.AlgebraicTopology.CechNerve
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Milnor's simplicial classifying space of a group object

For a group object `G` of a cartesian monoidal category, `EG•` is the simplicial object with
`EG_n = G^{n+1}` (Mathlib's `CategoryTheory.cechNerveTerminalFrom G`), on which `G` acts
levelwise by simultaneous left multiplication.  Its levelwise quotient is written here in the
coordinates based at the zeroth entry, so that its `n`-simplices are `G^n`.

## Main definitions

* `CategoryTheory.GrpObj.classifyingSimplicial`: the simplicial object `BG•`.
* `CategoryTheory.GrpObj.classifyingProjection`: the projection `EG• ⟶ BG•`.
* `CategoryTheory.GrpObj.isColimitClassifyingCofork`: in every degree the projection is the
  quotient of `EG_n` by the action of `G`.
-/

universe u v

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory MonObj

namespace CategoryTheory.GrpObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasFiniteProducts C]
  (G : C) [GrpObj G]

/-- The entries `(1, g₁, …, gₙ)` of the representative that starts with `1` in the orbit with
coordinates `(g₁, …, gₙ)`. -/
noncomputable def homogeneousEntry (n : ℕ) : Fin (n + 1) → ((∏ᶜ fun _ : Fin n => G) ⟶ G) :=
  Fin.cases 1 fun i => Pi.π _ i

lemma homogeneousEntry_zero (n : ℕ) : homogeneousEntry G n 0 = 1 := by
  simp only [homogeneousEntry, Fin.cases_zero]

lemma homogeneousEntry_succ (n : ℕ) (i : Fin n) :
    homogeneousEntry G n i.succ = Pi.π (fun _ : Fin n => G) i := by
  simp only [homogeneousEntry, Fin.cases_succ]

/-- The coordinates of the orbit of a point `h` of `G^{n+1}`, read on `T`-points: the quotients
`(h 0)⁻¹ * h j`. -/
noncomputable def orbitCoord {T : C} {n : ℕ} (h : Fin (n + 1) → (T ⟶ G)) :
    T ⟶ ∏ᶜ fun _ : Fin n => G :=
  Pi.lift fun j => (h 0)⁻¹ * h j.succ

lemma orbitCoord_entry {T : C} {n : ℕ} (h : Fin (n + 1) → (T ⟶ G)) (k : Fin (n + 1)) :
    orbitCoord G h ≫ homogeneousEntry G n k = (h 0)⁻¹ * h k := by
  cases k using Fin.cases with
  | zero => rw [homogeneousEntry_zero, MonObj.comp_one, inv_mul_cancel]
  | succ j => rw [homogeneousEntry_succ, orbitCoord, Pi.lift_π]

lemma hom_ext_entry {T : C} {n : ℕ} {f g : T ⟶ ∏ᶜ fun _ : Fin n => G}
    (h : ∀ k, f ≫ homogeneousEntry G n k = g ≫ homogeneousEntry G n k) : f = g :=
  Pi.hom_ext _ _ fun j => by simpa only [homogeneousEntry_succ] using h j.succ

lemma comp_orbitCoord {S T : C} {n : ℕ} (f : S ⟶ T) (h : Fin (n + 1) → (T ⟶ G)) :
    f ≫ orbitCoord G h = orbitCoord G fun k => f ≫ h k :=
  Pi.hom_ext _ _ fun j => by
    simp only [Category.assoc, orbitCoord, Pi.lift_π, MonObj.comp_mul, GrpObj.comp_inv]

lemma orbitCoord_homogeneousEntry (n : ℕ) : orbitCoord G (homogeneousEntry G n) = 𝟙 _ :=
  Pi.hom_ext _ _ fun j => by
    simp only [orbitCoord, Pi.lift_π, Category.id_comp, homogeneousEntry_zero,
      homogeneousEntry_succ, inv_one, _root_.one_mul]

lemma orbitCoord_comp {T : C} {m n : ℕ} (h : Fin (n + 1) → (T ⟶ G))
    (f : Fin (m + 1) → Fin (n + 1)) :
    orbitCoord G h ≫ orbitCoord G (fun k => homogeneousEntry G n (f k)) =
      orbitCoord G fun k => h (f k) :=
  hom_ext_entry G fun k => by
    simp only [Category.assoc, orbitCoord_entry, MonObj.comp_mul, GrpObj.comp_inv,
      _root_.mul_inv_rev, _root_.inv_inv, _root_.mul_assoc, mul_inv_cancel_left]

/-- The simplicial classifying space `BG• = EG•/G` of a group object `G`.  Its `n`-simplices are
`G^n`, the orbit of `(g₀, …, gₙ)` having the coordinates `(g₀⁻¹g₁, …, g₀⁻¹gₙ)`; a monotone map
`θ : [m] → [n]` sends the orbit of `h` to the orbit of `h ∘ θ`.  In particular the `i`th face
deletes the entry `g_i` of a representative.  See `CategoryTheory.GrpObj.classifyingProjection`
and `CategoryTheory.GrpObj.isColimitClassifyingCofork` for the quotient form.

See more: fock-goncharov-moduli-local-systems p.209
See more: fhlt-tqft-compact-lie-groups p.5
See more: fock-goncharov-moduli-local-systems p.209
Convention: `G` is a group object of any cartesian monoidal category with finite products, an algebraic group being one in schemes over the field; the quotient is written in coordinates based at entry `0`, faces are numbered from `0`, and the degeneracies, which repeat an entry, are included. -/
noncomputable def classifyingSimplicial : SimplicialObject C where
  obj n := ∏ᶜ fun _ : Fin n.unop.len => G
  map {m _} θ := orbitCoord G fun k => homogeneousEntry G m.unop.len (θ.unop.toOrderHom k)
  map_id n := orbitCoord_homogeneousEntry G n.unop.len
  map_comp {l _ _} f g := (orbitCoord_comp G
    (fun k => homogeneousEntry G l.unop.len (f.unop.toOrderHom k)) g.unop.toOrderHom).symm

/-- The projection `EG• ⟶ BG•`, sending a point of `G^{n+1}` to the coordinates of its orbit. -/
noncomputable def classifyingProjection : cechNerveTerminalFrom G ⟶ classifyingSimplicial G where
  app n := orbitCoord G fun k => Pi.π (fun _ : Fin (n.unop.len + 1) => G) k
  naturality m n θ := by
    dsimp only [classifyingSimplicial, cechNerveTerminalFrom]
    rw [orbitCoord_comp, comp_orbitCoord]
    simp only [Pi.lift_π]

/-- The simultaneous left multiplication `G ⊗ G^{n+1} ⟶ G^{n+1}`. -/
noncomputable def simultaneousMul (n : ℕ) :
    G ⊗ (∏ᶜ fun _ : Fin (n + 1) => G) ⟶ ∏ᶜ fun _ : Fin (n + 1) => G :=
  Pi.lift fun k =>
    fst G (∏ᶜ fun _ : Fin (n + 1) => G) * (snd G _ ≫ Pi.π (fun _ : Fin (n + 1) => G) k)

lemma simultaneousMul_orbitCoord (n : ℕ) :
    simultaneousMul G n ≫ orbitCoord G (fun k => Pi.π (fun _ : Fin (n + 1) => G) k) =
      snd G _ ≫ orbitCoord G (fun k => Pi.π (fun _ : Fin (n + 1) => G) k) :=
  hom_ext_entry G fun k => by
    simp only [Category.assoc, orbitCoord_entry, MonObj.comp_mul, GrpObj.comp_inv, simultaneousMul,
      Pi.lift_π, _root_.mul_inv_rev, _root_.mul_assoc, inv_mul_cancel_left]

/-- The cofork of the action and the second projection given by the projection to `BG_n`. -/
noncomputable def classifyingCofork (n : ℕ) :
    Cofork (simultaneousMul G n) (snd G (∏ᶜ fun _ : Fin (n + 1) => G)) :=
  Cofork.ofπ _ (simultaneousMul_orbitCoord G n)

/-- In degree `n`, the projection `G^{n+1} ⟶ G^n` is the quotient by the action of `G`. -/
noncomputable def isColimitClassifyingCofork (n : ℕ) : IsColimit (classifyingCofork G n) :=
  Cofork.IsColimit.mk _ (fun s => Pi.lift (homogeneousEntry G n) ≫ s.π)
    (fun s => by
      have h : orbitCoord G (fun k => Pi.π (fun _ : Fin (n + 1) => G) k) ≫
          Pi.lift (homogeneousEntry G n) =
          lift (Pi.π (fun _ : Fin (n + 1) => G) 0)⁻¹ (𝟙 _) ≫ simultaneousMul G n :=
        Pi.hom_ext _ _ fun k => by
          simp only [Category.assoc, simultaneousMul, Pi.lift_π, MonObj.comp_mul, orbitCoord_entry,
            lift_fst, lift_snd_assoc, Category.id_comp]
      change orbitCoord G _ ≫ Pi.lift (homogeneousEntry G n) ≫ s.π = s.π
      rw [← Category.assoc, h, Category.assoc, s.condition, lift_snd_assoc, Category.id_comp])
    (fun s m hm => by
      have h : Pi.lift (homogeneousEntry G n) ≫
          orbitCoord G (fun k => Pi.π (fun _ : Fin (n + 1) => G) k) = 𝟙 _ := by
        simp only [comp_orbitCoord, Pi.lift_π]
        exact orbitCoord_homogeneousEntry G n
      refine (Category.id_comp m).symm.trans ?_
      exact ((congrArg (· ≫ m) h.symm).trans (Category.assoc _ _ _)).trans
        (congrArg (Pi.lift (homogeneousEntry G n) ≫ ·) hm))

end CategoryTheory.GrpObj
