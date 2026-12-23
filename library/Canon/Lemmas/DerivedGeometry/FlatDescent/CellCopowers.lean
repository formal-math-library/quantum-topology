import Canon.DerivedGeometry.DG.Algebra
import Canon.Lemmas.DerivedGeometry.AnimatedDG.SemifreeHom
import Canon.Lemmas.DerivedGeometry.Cells.PushExtension
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Mathlib.CategoryTheory.FintypeCat

/-!
# Copowers of a cell extension

For a cell extension `E` of a commutative dg algebra `R` the coproduct under `R` of `n` copies of
`E.total` is formed by pushing `E` forward `n` times.  It is functorial in finite sets, and for
semifree `R` it is semifree.

## Main definitions and results

* `DerivedGeometry.CellExtension.copower E n`, with `copowerBase` and `copowerPoint`.
* `DerivedGeometry.CellExtension.existsUnique_copower`: the universal property.
* `DerivedGeometry.CellExtension.copowerFunctor`: the functor on finite sets.
-/

universe v u

open CategoryTheory

namespace DerivedGeometry.CellExtension

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k} (E : CellExtension R)

/-- The copowers, with their structure maps. -/
noncomputable def copowerData : ℕ → Σ P : CommDGAlgCat.{u} k, (R ⟶ P)
  | 0 => ⟨R, 𝟙 R⟩
  | n + 1 =>
    ⟨(E.push (copowerData n).2).total, (copowerData n).2 ≫ (E.push (copowerData n).2).incl⟩

/-- The coproduct under `R` of `n` copies of `E.total`. -/
noncomputable def copower (n : ℕ) : CommDGAlgCat.{u} k :=
  (E.copowerData n).1

/-- The structure map of a copower. -/
noncomputable def copowerBase (n : ℕ) : R ⟶ E.copower n :=
  (E.copowerData n).2

/-- The inclusion of a copower in the next one. -/
noncomputable def copowerIncl (n : ℕ) : E.copower n ⟶ E.copower (n + 1) :=
  (E.push (E.copowerBase n)).incl

/-- The maps from `E.total` to a copower. -/
noncomputable def copowerPoint : ∀ n : ℕ, Fin n → (E.total ⟶ E.copower n)
  | 0 => Fin.elim0
  | n + 1 => Fin.cases (E.pushHom (E.copowerBase n)) fun i => copowerPoint n i ≫ E.copowerIncl n

theorem copowerBase_zero : E.copowerBase 0 = 𝟙 R := rfl

theorem copowerBase_succ (n : ℕ) :
    E.copowerBase (n + 1) = E.copowerBase n ≫ E.copowerIncl n := rfl

theorem copowerPoint_zero (n : ℕ) :
    E.copowerPoint (n + 1) 0 = E.pushHom (E.copowerBase n) := rfl

theorem copowerPoint_succ (n : ℕ) (i : Fin n) :
    E.copowerPoint (n + 1) i.succ = E.copowerPoint n i ≫ E.copowerIncl n := rfl

theorem incl_copowerPoint :
    ∀ (n : ℕ) (i : Fin n), E.incl ≫ E.copowerPoint n i = E.copowerBase n
  | 0, i => i.elim0
  | n + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact E.incl_pushHom _
    · rw [copowerPoint_succ, ← Category.assoc, incl_copowerPoint n j, copowerBase_succ]

/-- **The universal property of the copowers.** -/
theorem existsUnique_copower : ∀ (n : ℕ) {S : CommDGAlgCat.{u} k} (g : R ⟶ S)
    (f : Fin n → (E.total ⟶ S)), (∀ i, E.incl ≫ f i = g) →
      ∃! h : E.copower n ⟶ S,
        E.copowerBase n ≫ h = g ∧ ∀ i, E.copowerPoint n i ≫ h = f i
  | 0, S, g, f, _ => ⟨g, ⟨Category.id_comp g, fun i => i.elim0⟩, fun h hh =>
      (Category.id_comp h).symm.trans hh.1⟩
  | n + 1, S, g, f, hf => by
    obtain ⟨h', ⟨hb, hp⟩, hu⟩ :=
      existsUnique_copower n g (fun i => f i.succ) fun i => hf i.succ
    have sq : E.incl ≫ f 0 = E.copowerBase n ≫ h' := (hf 0).trans hb.symm
    have hpush := E.isPushout_pushHom (E.copowerBase n)
    refine ⟨hpush.desc (f 0) h' sq, ⟨?_, fun i => ?_⟩, fun h hh => ?_⟩
    · exact (Category.assoc (E.copowerBase n) (E.copowerIncl n) (hpush.desc (f 0) h' sq)).trans
        ((congrArg (E.copowerBase n ≫ ·) (hpush.inr_desc _ _ sq)).trans hb)
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact hpush.inl_desc _ _ sq
      · exact (Category.assoc (E.copowerPoint n j) (E.copowerIncl n)
          (hpush.desc (f 0) h' sq)).trans 
            ((congrArg (E.copowerPoint n j ≫ ·) (hpush.inr_desc _ _ sq)).trans (hp j))
    · refine hpush.hom_ext ((hh.2 0).trans (hpush.inl_desc _ _ sq).symm) ?_
      refine (hu (E.copowerIncl n ≫ h) ⟨?_, fun j => ?_⟩).trans (hpush.inr_desc _ _ sq).symm
      · exact (Category.assoc (E.copowerBase n) (E.copowerIncl n) h).symm.trans hh.1
      · exact (Category.assoc (E.copowerPoint n j) (E.copowerIncl n) h).symm.trans (hh.2 j.succ)

/-- Maps out of a copower agree when they agree on the base and at every point. -/
theorem copower_hom_ext {n : ℕ} {S : CommDGAlgCat.{u} k} {h h' : E.copower n ⟶ S}
    (hb : E.copowerBase n ≫ h = E.copowerBase n ≫ h')
    (hp : ∀ i, E.copowerPoint n i ≫ h = E.copowerPoint n i ≫ h') : h = h' :=
  (E.existsUnique_copower n _ _ fun i => by
    rw [← Category.assoc, incl_copowerPoint]).unique ⟨rfl, fun _ => rfl⟩
      ⟨hb.symm, fun i => (hp i).symm⟩

/-- The map of copowers given by a map of finite sets. -/
noncomputable def copowerMap {m n : ℕ} (α : Fin m → Fin n) : E.copower m ⟶ E.copower n :=
  (E.existsUnique_copower m (E.copowerBase n) (fun i => E.copowerPoint n (α i))
    fun i => E.incl_copowerPoint n (α i)).choose

theorem copowerBase_copowerMap {m n : ℕ} (α : Fin m → Fin n) :
    E.copowerBase m ≫ E.copowerMap α = E.copowerBase n :=
  (E.existsUnique_copower m _ _ fun i => E.incl_copowerPoint n (α i)).choose_spec.1.1

theorem copowerPoint_copowerMap {m n : ℕ} (α : Fin m → Fin n) (i : Fin m) :
    E.copowerPoint m i ≫ E.copowerMap α = E.copowerPoint n (α i) :=
  (E.existsUnique_copower m _ _ fun i => E.incl_copowerPoint n (α i)).choose_spec.1.2 i

/-- The copowers, as a functor on finite sets. -/
noncomputable def copowerFunctor : FintypeCat.Skeleton.{v} ⥤ CommDGAlgCat.{u} k where
  obj a := E.copower a.len
  map α := E.copowerMap fun i => (α ⟨i⟩).down
  map_id a := E.copower_hom_ext (by rw [copowerBase_copowerMap, Category.comp_id]) fun i => by
    rw [copowerPoint_copowerMap, Category.comp_id]
    rfl
  map_comp {a b c} α β := E.copower_hom_ext
    (by rw [← Category.assoc, copowerBase_copowerMap, copowerBase_copowerMap,
      copowerBase_copowerMap])
    fun i => by
      rw [← Category.assoc, copowerPoint_copowerMap, copowerPoint_copowerMap,
        copowerPoint_copowerMap]
      rfl

/-- The map from the first copower back to `E.total`. -/
noncomputable def copowerOneDesc : E.copower 1 ⟶ E.total :=
  (E.existsUnique_copower 1 E.incl (fun _ => 𝟙 _) fun _ => Category.comp_id _).choose

theorem copowerPoint_copowerOneDesc : E.copowerPoint 1 0 ≫ E.copowerOneDesc = 𝟙 _ :=
  (E.existsUnique_copower 1 E.incl (fun _ => 𝟙 _) fun _ => Category.comp_id _).choose_spec.1.2 0

theorem copowerOneDesc_copowerPoint : E.copowerOneDesc ≫ E.copowerPoint 1 0 = 𝟙 _ := by
  refine E.copower_hom_ext ?_ fun i => ?_
  · rw [← Category.assoc, Category.comp_id]
    exact (congrArg (· ≫ _) (E.existsUnique_copower 1 E.incl (fun _ => 𝟙 _)
      fun _ => Category.comp_id _).choose_spec.1.1).trans (E.incl_copowerPoint 1 0)
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [← Category.assoc, copowerPoint_copowerOneDesc, Category.id_comp, Category.comp_id]

variable {E}

/-- The copowers of a semifree algebra are semifree. -/
theorem isSemifree_copower (hR : IsSemifree R) : ∀ n, IsSemifree (E.copower n)
  | 0 => hR
  | n + 1 => isSemifree_total (E := E.push (E.copowerBase n)) (isSemifree_copower hR n)

end DerivedGeometry.CellExtension
