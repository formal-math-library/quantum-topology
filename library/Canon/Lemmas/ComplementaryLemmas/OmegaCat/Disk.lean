import Canon.CategoryTheory.Omega.Cell.StrictDisk

/-!
# Strict ω-functors from the disks

Strict ω-functors from the `n`-disk to `X` are the `n`-cells of `X`, and a strict ω-functor from the
boundary of the `(n + 1)`-disk is determined by two `n`-cells.

## Main results

* `ComplementaryLemmas.OmegaCat.disk_hom_ext`, `ComplementaryLemmas.OmegaCat.exists_disk_hom`
* `ComplementaryLemmas.OmegaCat.diskBoundary_hom_ext`
-/

universe u

open CategoryTheory

namespace ComplementaryLemmas.OmegaCat

variable {A B X : OmegaCat.{u}}

/-- The `n`-source (`i = false`) and the `n`-target (`i = true`) of the `(n + 1)`-disk, as cells of
its boundary. -/
def side (i : Bool) : ∀ n : ℕ, (diskBoundary.{u} (n + 1)).carrier
  | 0 => .pole i
  | n + 1 => .cell (side i n)

/-- The top cell of the `n`-disk has dimension `n`. -/
theorem src_diskCell : ∀ n : ℕ, (disk.{u} n).str.src n (diskCell n) = diskCell n
  | 0 => rfl
  | n + 1 => congrArg SuspCell.cell (src_diskCell n)

/-- The first side of the boundary is the source of the top cell. -/
theorem diskIncl_side_false : ∀ n : ℕ, (diskIncl.{u} (n + 1)).toFun (side false n) =
    (disk (n + 1)).str.src n (diskCell (n + 1))
  | 0 => rfl
  | n + 1 => congrArg SuspCell.cell (diskIncl_side_false n)

/-- The second side of the boundary is the target of the top cell. -/
theorem diskIncl_side_true : ∀ n : ℕ, (diskIncl.{u} (n + 1)).toFun (side true n) =
    (disk (n + 1)).str.tgt n (diskCell (n + 1))
  | 0 => rfl
  | n + 1 => congrArg SuspCell.cell (diskIncl_side_true n)

/-- All cells of the boundary of the `(n + 1)`-disk have dimension at most `n`. -/
theorem src_diskBoundary : ∀ (n : ℕ) (a : (diskBoundary.{u} (n + 1)).carrier),
    (diskBoundary (n + 1)).str.src n a = a
  | 0, .pole _ => rfl
  | _ + 1, .pole _ => rfl
  | n + 1, .cell a => congrArg SuspCell.cell (src_diskBoundary n a)

/-- Strict ω-functors from a suspension are equal if they agree on the poles and the functors to the
morphisms between the poles are equal. -/
theorem susp_hom_ext {f g : susp A ⟶ X} (h : ∀ i, f.toFun (.pole i) = g.toFun (.pole i))
    (h' : ∀ u v : A ⟶ mor (mapObj f (pole A false)) (mapObj f (pole A true)),
      (∀ a, (u.toFun a).1 = f.toFun (.cell a)) → (∀ a, (v.toFun a).1 = g.toFun (.cell a)) →
        u = v) : f = g := by
  have e := h' (suspLift f rfl rfl) (suspLift g (x := mapObj f (pole A false))
    (y := mapObj f (pole A true)) (Subtype.ext (h false).symm) (Subtype.ext (h true).symm))
    (fun _ => rfl) fun _ => rfl
  refine hom_ext fun a => ?_
  obtain i | a := a
  · exact h i
  · exact congrArg (fun F : A ⟶ mor (mapObj f (pole A false)) (mapObj f (pole A true)) =>
      (F.toFun a).1) e

/-- The poles of a suspension are the source and the target of every cell. -/
theorem map_pole (f : susp A ⟶ X) (a : A.carrier) :
    f.toFun (.pole false) = X.str.src 0 (f.toFun (.cell a)) ∧
      f.toFun (.pole true) = X.str.tgt 0 (f.toFun (.cell a)) :=
  ⟨f.map_src 0 (.cell a), f.map_tgt 0 (.cell a)⟩

/-- A strict ω-functor from the `n`-disk is determined by the image of the top cell. -/
theorem disk_hom_ext {n : ℕ} {f g : disk n ⟶ X} (h : f.toFun (diskCell n) = g.toFun (diskCell n)) :
    f = g := by
  induction n generalizing X with
  | zero => exact hom_ext fun _ => h
  | succ n ih =>
    refine susp_hom_ext (fun i => ?_) fun u v hu hv => ih (Subtype.ext ?_)
    swap
    · exact (hu _).trans (h.trans (hv _).symm)
    obtain ⟨f₀, f₁⟩ := map_pole f (diskCell n)
    obtain ⟨g₀, g₁⟩ := map_pole g (diskCell n)
    have h' : f.toFun (.cell (diskCell n)) = g.toFun (.cell (diskCell n)) := h
    cases i
    · exact f₀.trans ((congrArg (X.str.src 0) h').trans g₀.symm)
    · exact f₁.trans ((congrArg (X.str.tgt 0) h').trans g₁.symm)

/-- Every `n`-cell is the image of the top cell of the `n`-disk. -/
theorem exists_disk_hom {n : ℕ} {x : X.carrier} (hx : X.str.src n x = x) :
    ∃ f : disk n ⟶ X, f.toFun (diskCell n) = x := by
  induction n generalizing X with
  | zero => exact ⟨ptTo ⟨x, hx⟩, rfl⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih (X := mor (source x) (target x)) (x := ⟨x, rfl, rfl⟩) (Subtype.ext hx)
    exact ⟨suspDesc f, congrArg Subtype.val hf⟩

/-- A strict ω-functor from the boundary of the `(n + 1)`-disk is determined by the images of the
two sides. -/
theorem diskBoundary_hom_ext {n : ℕ} {f g : diskBoundary (n + 1) ⟶ X}
    (h : ∀ i, f.toFun (side i n) = g.toFun (side i n)) : f = g := by
  induction n generalizing X with
  | zero => exact susp_hom_ext h fun _ _ _ _ => hom_ext fun a => nomatch a
  | succ n ih =>
    refine susp_hom_ext (fun i => ?_) fun u v hu hv => ih fun i => Subtype.ext ?_
    swap
    · exact (hu _).trans ((h i).trans (hv _).symm)
    obtain ⟨f₀, f₁⟩ := map_pole f (side false n)
    obtain ⟨g₀, g₁⟩ := map_pole g (side false n)
    have h' : f.toFun (.cell (side false n)) = g.toFun (.cell (side false n)) := h false
    cases i
    · exact f₀.trans ((congrArg (X.str.src 0) h').trans g₀.symm)
    · exact f₁.trans ((congrArg (X.str.tgt 0) h').trans g₁.symm)

end ComplementaryLemmas.OmegaCat
