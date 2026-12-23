import Canon.Lemmas.DerivedGeometry.Cells.Tower

/-!
# Factorisations of maps of connective commutative dg algebras

Over a `ℚ`-algebra a map `f : B ⟶ C` of connective commutative dg algebras factors as a cell
extension followed by a map that is surjective in each degree and has acyclic kernel. The cells of
degree `m` are all pairs of an element `a` of degree `m` of `C` and a cycle `z` of degree `m - 1`
of the extension by the cells of lower degree with `z ↦ d a`; such a cell has differential `z` and
goes to `a`. As no choice is made, the factorisation is a strict functor of `f`.

* `DerivedGeometry.CellExtension.Factorization.extension`: the extension.
* `DerivedGeometry.CellExtension.Factorization.proj`: the map to the target.
* `DerivedGeometry.CellExtension.exists_factorization`: its properties.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.CellExtension

attribute [local instance] CellExtension.order

variable {k : Type u} [CommRing k] [Algebra ℚ k]

namespace Factorization

variable {B C : CommDGAlgCat.{u} k}

/-- The cells of degree `m` over an algebra with a map to the target: an element of the target and
a cycle over its differential. -/
abbrev Cell {R : CommDGAlgCat.{u} k} (q : R ⟶ C) (m : ℕ) : Type u :=
  {p : C.obj.deg (m : ℤ) × R.obj.carrier //
    p.2 ∈ R.obj.deg ((m : ℤ) - 1) ∧ R.obj.d p.2 = 0 ∧ q.hom.toAlgHom p.2 = C.obj.d p.1.1}

/-- The extension of an algebra with a map to the target by all cells of degree `m`. -/
noncomputable abbrev stageCells {R : CommDGAlgCat.{u} k} (q : R ⟶ C) (m : ℕ) : CellExtension R :=
  ofCycles R (fun _ : Cell q m => m) (fun p => p.1.2) (fun p => p.2.1) fun p => p.2.2.1

theorem stageValue_mem {R : CommDGAlgCat.{u} k} (q : R ⟶ C) (m : ℕ) (p : (stageCells q m).Index) :
    p.1.1.1 ∈ C.obj.deg ((stageCells q m).degree p : ℤ) :=
  p.1.1.2

/-- The rule of the factorisation: all cells, with the map to the target as state. -/
noncomputable def tower (f : B ⟶ C) : CellTower.{u} B where
  State _ R := R ⟶ C
  base := f
  Cell {m} {_} q := Cell q m
  cycle _ p := p.1.2
  cycle_mem _ p := p.2.1
  d_cycle _ p := p.2.2.1
  next {m} {_} q := lift (E := stageCells q m) q (stageValue_mem q m) fun p =>
    p.2.2.2.symm.trans (extend_coeff (E := stageCells q m) q (stageValue_mem q m) p.1.2).symm

variable (f : B ⟶ C)

theorem next_state_incl (m : ℕ) (a : ((tower f).stage m).R.obj.carrier) :
    ((tower f).stage (m + 1)).state.hom.toAlgHom (((tower f).cells m).incl.hom.toAlgHom a) =
      ((tower f).stage m).state.hom.toAlgHom a :=
  extend_coeff (E := (tower f).cells m) ((tower f).stage m).state
    (stageValue_mem ((tower f).stage m).state m) a

theorem next_state_gen (m : ℕ) (p : ((tower f).cells m).Index) :
    ((tower f).stage (m + 1)).state.hom.toAlgHom (((tower f).cells m).gen p) = p.1.1.1 :=
  extend_gen (E := (tower f).cells m) ((tower f).stage m).state
    (stageValue_mem ((tower f).stage m).state m) p

/-- The extension. -/
noncomputable abbrev extension : CellExtension B :=
  (tower f).extension

theorem value_mem (p : (extension f).Index) :
    p.2.1.1.1 ∈ C.obj.deg ((extension f).degree p : ℤ) :=
  p.2.1.1.2

theorem extend_emb (m : ℕ) (x : ((tower f).stage m).R.obj.carrier) :
    extend (E := extension f) f (value_mem f) ((tower f).emb m x) =
      ((tower f).stage m).state.hom.toAlgHom x := by
  let ev : (tower f).target.obj.carrier →ₐ[k] C.obj.carrier :=
    extend (E := extension f) f (value_mem f)
  show ev ((tower f).emb m x) = _
  induction m with
  | zero => exact extend_coeff (E := extension f) f (value_mem f) x
  | succ m ih =>
    refine DFunLike.congr_fun (algHom_ext (E := (tower f).cells m)
      (φ := ev.comp ((tower f).emb (m + 1)))
      (ψ := ((tower f).stage (m + 1)).state.hom.toAlgHom) (fun a => ?_) fun p => ?_) x
    · exact ((congrArg ev ((tower f).emb_succ_incl m a)).trans (ih a)).trans
        (next_state_incl f m a).symm
    · exact ((congrArg ev ((tower f).emb_succ_gen m p)).trans
        (extend_gen (E := extension f) f (value_mem f) (⟨m, p⟩ : (tower f).Index))).trans
        (next_state_gen f m p).symm

/-- The map from the extension to the target. -/
noncomputable def proj : (extension f).total ⟶ C :=
  lift (E := extension f) f (value_mem f) fun p =>
    p.2.2.2.2.symm.trans (extend_emb f p.1 p.2.1.2).symm

theorem incl_proj : (extension f).incl ≫ proj f = f :=
  incl_lift (E := extension f) f (value_mem f) _

theorem proj_gen (p : (extension f).Index) :
    (proj f).hom.toAlgHom ((extension f).gen p) = p.2.1.1.1 :=
  lift_gen (E := extension f) f (value_mem f) _ p

theorem proj_emb (m : ℕ) (x : ((tower f).stage m).R.obj.carrier) :
    (proj f).hom.toAlgHom ((tower f).emb m x) = ((tower f).stage m).state.hom.toAlgHom x :=
  extend_emb f m x

/-- The cell of an element of degree `m` and a cycle over its differential. -/
noncomputable def cell {m : ℕ} (a : C.obj.deg (m : ℤ)) (z : ((tower f).stage m).R.obj.carrier)
    (hz : z ∈ ((tower f).stage m).R.obj.deg ((m : ℤ) - 1)) (hdz : ((tower f).stage m).R.obj.d z = 0)
    (hqz : ((tower f).stage m).state.hom.toAlgHom z = C.obj.d a.1) : ((tower f).cells m).Index :=
  ⟨(a, z), hz, hdz, hqz⟩

end Factorization

open Factorization in
/-- The map from the extension to the target is surjective in each degree. -/
theorem Factorization.exists_proj_eq {B C : CommDGAlgCat.{u} k} (f : B ⟶ C)
    (hC : ∀ m : ℤ, m < 0 → ∀ c ∈ C.obj.deg m, c = 0) (m : ℤ) (c : C.obj.carrier)
    (hc : c ∈ C.obj.deg m) :
    ∃ x ∈ (extension f).total.obj.deg m, (proj f).hom.toAlgHom x = c := by
  rcases lt_or_ge m 0 with hm | hm
  · exact ⟨0, zero_mem _, by rw [map_zero, hC m hm c hc]⟩
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  obtain ⟨z, hz, hdz, hqz⟩ : ∃ z ∈ ((tower f).stage j).R.obj.deg ((j : ℤ) - 1),
      ((tower f).stage j).R.obj.d z = 0 ∧ ((tower f).stage j).state.hom.toAlgHom z = C.obj.d c := by
    cases j with
    | zero =>
      exact ⟨0, zero_mem _, map_zero _,
        (map_zero _).trans (hC _ (by simp) _ (C.obj.d_mem hc)).symm⟩
    | succ j =>
      have e : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by omega
      have hdc : C.obj.d c ∈ C.obj.deg (j : ℤ) := e ▸ C.obj.d_mem hc
      let p : ((tower f).cells j).Index := cell f ⟨C.obj.d c, hdc⟩ 0 (zero_mem _) (map_zero _)
        ((map_zero _).trans (C.obj.d_d c).symm)
      exact ⟨((tower f).cells j).gen p, e.symm ▸ ((tower f).cells j).gen_mem p,
        ((tower f).d_gen j p).trans (map_zero _), next_state_gen f j p⟩
  let p : ((tower f).cells j).Index := cell f ⟨c, hc⟩ z hz hdz hqz
  exact ⟨(extension f).gen ⟨j, p⟩, CellExtension.gen_mem (extension f) ⟨j, p⟩,
    proj_gen f ⟨j, p⟩⟩

open Factorization in
/-- Every cycle of the kernel of the map from the extension to the target bounds in it. -/
theorem Factorization.exists_primitive {B C : CommDGAlgCat.{u} k} (f : B ⟶ C)
    (hB : ∀ m : ℤ, m < 0 → ∀ a ∈ B.obj.deg m, a = 0) (m : ℤ)
    (x : (extension f).total.obj.carrier) (hx : x ∈ (extension f).total.obj.deg m)
    (hqx : (proj f).hom.toAlgHom x = 0) (hdx : (extension f).total.obj.d x = 0) :
    ∃ w ∈ (extension f).total.obj.deg (m + 1),
      (proj f).hom.toAlgHom w = 0 ∧ (extension f).total.obj.d w = x := by
  rcases lt_or_ge m 0 with hm | hm
  · exact ⟨0, zero_mem _, map_zero _, by
      rw [map_zero, eq_zero_of_neg (extension f) hB m hm x hx]⟩
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  have hz : (tower f).emb (j + 1) ((tower f).retract (j + 1) x) = x := (tower f).emb_retract hB hx
  have e : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by omega
  let p : ((tower f).cells (j + 1)).Index := cell f (0 : C.obj.deg ((j + 1 : ℕ) : ℤ))
    ((tower f).retract (j + 1) x)
    (e.symm ▸ algLift_mem (E := extension f) _ ((tower f).stageIncl (j + 1)).hom.map_mem
      ((tower f).retractValue_mem (j + 1)) hx)
    (((tower f).retract_emb (j + 1) _).symm.trans ((congrArg ((tower f).retract (j + 1))
      (((tower f).d_emb (j + 1) _).symm.trans ((congrArg _ hz).trans hdx))).trans (map_zero _)))
    (((proj_emb f (j + 1) _).symm.trans ((congrArg _ hz).trans hqx)).trans (map_zero _).symm)
  exact ⟨(extension f).gen ⟨j + 1, p⟩,
    (show ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 from Nat.cast_succ j) ▸
      CellExtension.gen_mem (extension f) ⟨j + 1, p⟩,
    proj_gen f ⟨j + 1, p⟩, (CellExtension.d_gen (extension f) ⟨j + 1, p⟩).trans hz⟩

open Factorization in
/-- **Factorisation.** Every map of connective commutative dg algebras is a cell extension
followed by a map that is surjective in each degree and in whose kernel every cycle bounds. -/
theorem exists_factorization {B C : CommDGAlgCat.{u} k} (f : B ⟶ C)
    (hB : ∀ m : ℤ, m < 0 → ∀ a ∈ B.obj.deg m, a = 0)
    (hC : ∀ m : ℤ, m < 0 → ∀ c ∈ C.obj.deg m, c = 0) :
    ∃ (E : CellExtension B) (q : E.total ⟶ C), E.incl ≫ q = f ∧
      (∀ m, ∀ c ∈ C.obj.deg m, ∃ p ∈ E.total.obj.deg m, q.hom.toAlgHom p = c) ∧
      ∀ m, ∀ p ∈ E.total.obj.deg m, q.hom.toAlgHom p = 0 → E.total.obj.d p = 0 →
        ∃ w ∈ E.total.obj.deg (m + 1), q.hom.toAlgHom w = 0 ∧ E.total.obj.d w = p :=
  ⟨extension f, proj f, incl_proj f, exists_proj_eq f hC, exists_primitive f hB⟩

end DerivedGeometry.CellExtension
