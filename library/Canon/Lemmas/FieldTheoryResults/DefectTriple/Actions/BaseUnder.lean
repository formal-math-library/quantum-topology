/-
The algebra colours and the module colour under a split family.
-/
import Canon.Lemmas.InfinityCat.KanExtension.Cells
import Canon.Lemmas.InfinityCat.KanExtension.ReflectivePairing
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Actions.NonAbsorbing

/-!
# The objects under a split family with algebra colours only or with the module colour

Among the morphisms that absorb no algebra colour, the arrows from a split family to the families
of algebra colours and to the module colour have as a reflective part the forgetting of the module
colours, when an algebra colour is left, the projections to the module points, and the arrow to
the empty family.  The former are the cells: they form a discrete category and receive nothing
from the latter.

See more: Lurie, *Higher algebra*, Remark 2.1.2.19 and 4.2.4.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.NonAbsorbing.IsBaseOp`, the algebra colours and the module colour.
* `NonAbsorbing.cell`, `NonAbsorbing.zeroUnder`, `NonAbsorbing.hasReflections_isPiece`.
-/

universe u

open CategoryTheory Opposite InfinityCat InfinityCat.KanExtension InfinityCat.Reflective

noncomputable section

namespace FieldTheoryResults.DefectTriple.NonAbsorbing

open SplitFamily

/-- The families of algebra colours and the module colour, in the opposite category. -/
abbrev IsBaseOp : NonAbsorbing.{u}ᵒᵖ → Prop :=
  fun a => IsAlgebra a.unop ∨ a.unop = module

variable (X : NonAbsorbing.{u})

/-- An arrow to one of these, as an object under `X`. -/
def mkUnder {a : NonAbsorbing.{u}} (ha : IsAlgebra a ∨ a = module) (g : X ⟶ a) :
    Below IsBaseOp (op X) :=
  CostructuredArrow.mk
    (Y := (⟨op a, ha⟩ : ObjectProperty.FullSubcategory IsBaseOp.{u})) g.op

variable {X}

/-- Every object under `X` is one of these. -/
theorem exists_eq_mkUnder (e : Below IsBaseOp (op X)) :
    ∃ (a : NonAbsorbing.{u}) (ha : IsAlgebra a ∨ a = module) (g : X ⟶ a),
      e = mkUnder X ha g := by
  obtain ⟨⟨⟨a⟩, ha⟩, ⟨⟨⟩⟩, k⟩ := e
  exact ⟨a, ha, k.unop, rfl⟩

/-- An arrow between objects under `X`, from one of the category. -/
def mkUnderHom {a a' : NonAbsorbing.{u}} {ha : IsAlgebra a ∨ a = module}
    {ha' : IsAlgebra a' ∨ a' = module} {g : X ⟶ a} {g' : X ⟶ a'} (h : a ⟶ a')
    (w : g ≫ h = g') : mkUnder X ha' g' ⟶ mkUnder X ha g :=
  CostructuredArrow.homMk (ObjectProperty.homMk h.op) (Quiver.Hom.unop_inj w)

/-- The triangle of an arrow between objects under `X`. -/
theorem underHom_comm {e e' : Below IsBaseOp (op X)} (k : e ⟶ e') :
    e'.hom.unop ≫ k.left.hom.unop = e.hom.unop :=
  congrArg Quiver.Hom.unop (CostructuredArrow.w k)

/-- An arrow between objects under `X` is determined by that of the category. -/
theorem underHom_ext {e e' : Below IsBaseOp (op X)} {k k' : e ⟶ e'}
    (h : k.left.hom.unop = k'.left.hom.unop) : k = k' :=
  CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj h))

variable (X)

/-- The arrow to the empty family, as an object under `X`. -/
abbrev zeroUnder : Below IsBaseOp (op X) :=
  mkUnder X (Or.inl isAlgebra_empty) (toEmpty X)

/-- The cells: the module points, and the algebra colours if there are some. -/
abbrev CellAt : Type :=
  {c : Option (ModuleAt X) // c = none → Nonempty (AlgebraPoint X.obj)}

/-- The object of the `c`th cell. -/
def cell : CellAt X → Below IsBaseOp (op X)
  | ⟨none, _⟩ => mkUnder X (Or.inl (isAlgebra_dropObj X)) (toDrop X)
  | ⟨some i, _⟩ => mkUnder X (Or.inr rfl) (toModule X i)

/-- The cells, as objects under `X`. -/
abbrev IsCell : ObjectProperty (Below IsBaseOp (op X)) :=
  fun e => ∃ c, e = cell X c

/-- The cells and the arrow to the empty family. -/
abbrev IsPiece : ObjectProperty (Below IsBaseOp (op X)) :=
  fun e => e = zeroUnder X ∨ IsCell X e

variable {X}

/-- A forgetting of the module colours that leaves an algebra colour is not null. -/
theorem not_isNull_toDrop (h : Nonempty (AlgebraPoint X.obj)) : ¬ IsNull (toDrop X) :=
  fun hn => ((isNull_toDrop_iff X).1 hn).false h.some

/-- An arrow through the module colour to algebra colours is null. -/
theorem isNull_module_comp {a : NonAbsorbing.{u}} (ha : IsAlgebra a) (g : X ⟶ module)
    (h : module ⟶ a) : IsNull (g ≫ h) := by
  obtain ⟨_, e⟩ := isNull_of_module ha h
  rw [e, ← Category.assoc]
  exact isNull_comp ha _ _

variable (X) in
/-- **The other objects reflect into the cells and the arrow to the empty family.** -/
theorem hasReflections_isPiece : HasReflections (IsPiece X) := by
  intro e he
  obtain ⟨a, ha, g, rfl⟩ := exists_eq_mkUnder e
  rcases id ha with haA | rfl
  swap
  · obtain ⟨i, rfl⟩ := exists_eq_toModule g
    exact absurd (Or.inr ⟨⟨some i, nofun⟩, rfl⟩) he
  by_cases hg : IsNull g
  · obtain ⟨-, rfl⟩ := hg
    refine ⟨zeroUnder X, mkUnderHom (fromEmpty haA) rfl, Or.inl rfl, fun {e'} he' k => ?_⟩
    obtain ⟨a', ha', g', rfl⟩ := exists_eq_mkUnder e'
    refine ⟨mkUnderHom (g := g') (toEmpty a') (hom_empty_ext _ _), underHom_ext ?_,
      fun m _ => underHom_ext (hom_empty_ext _ _)⟩
    have hk : g' ≫ k.left.hom.unop = toEmpty X ≫ fromEmpty haA := underHom_comm k
    show toEmpty a' ≫ fromEmpty haA = k.left.hom.unop
    rcases he' with h | ⟨⟨_ | i, hc⟩, h⟩
    · obtain rfl : a' = empty := congrArg (fun z => z.left.obj.unop) h
      rw [show toEmpty empty.{u} = 𝟙 _ from hom_empty_ext _ _]
      exact (Category.id_comp _).trans (hom_from_empty_ext _ _)
    · obtain rfl : a' = dropObj X := congrArg (fun z => z.left.obj.unop) h
      obtain rfl : g' = toDrop X := by
        have := congr_arg_heq (fun z : Below IsBaseOp (op X) => z.hom.unop) h
        exact eq_of_heq this
      refine (existsUnique_toDrop haA (toEmpty X ≫ fromEmpty haA)).unique ?_ hk
      rw [← Category.assoc, hom_empty_ext (toDrop X ≫ toEmpty _) (toEmpty X)]
    · obtain rfl : a' = module := congrArg (fun z => z.left.obj.unop) h
      obtain ⟨_, e'⟩ := isNull_of_module haA k.left.hom.unop
      exact e'.symm
  · obtain ⟨h, hh, -⟩ := existsUnique_toDrop haA g
    have hne : Nonempty (AlgebraPoint X.obj) := by
      by_contra hE
      refine hg (hh ▸ IsNull.comp ((isNull_toDrop_iff X).2 ⟨fun x => hE ⟨x⟩⟩) haA h)
    refine ⟨cell X ⟨none, fun _ => hne⟩, mkUnderHom h hh, Or.inr ⟨_, rfl⟩, fun {e'} he' k => ?_⟩
    obtain ⟨a', ha', g', rfl⟩ := exists_eq_mkUnder e'
    have hk : g' ≫ k.left.hom.unop = g := underHom_comm k
    rcases he' with h' | ⟨⟨_ | i, hc⟩, h'⟩
    · obtain rfl : a' = empty := congrArg (fun z => z.left.obj.unop) h'
      exact absurd (hk ▸ isNull_comp haA g' _) hg
    · obtain rfl : a' = dropObj X := congrArg (fun z => z.left.obj.unop) h'
      obtain rfl : g' = toDrop X := by
        have := congr_arg_heq (fun z : Below IsBaseOp (op X) => z.hom.unop) h'
        exact eq_of_heq this
      refine ⟨mkUnderHom (g := toDrop X) (𝟙 _) (Category.comp_id _), underHom_ext ?_,
        fun m _ => underHom_ext ?_⟩
      · refine (Category.id_comp h).trans ?_
        exact (existsUnique_toDrop haA g).unique hh hk
      · exact (existsUnique_toDrop (isAlgebra_dropObj X) (toDrop X)).unique
          (underHom_comm m) (Category.comp_id _)
    · obtain rfl : a' = module := congrArg (fun z => z.left.obj.unop) h'
      exact absurd (hk ▸ isNull_module_comp haA g' _) hg

/-- The cells are distinct. -/
theorem cell_injective : Function.Injective (cell X) := by
  rintro ⟨_ | i, hi⟩ ⟨_ | j, hj⟩ h
  · rfl
  · exact absurd (congrArg (fun z => z.left.obj.unop) h) (ne_module (isAlgebra_dropObj X))
  · exact absurd (congrArg (fun z => z.left.obj.unop) h).symm (ne_module (isAlgebra_dropObj X))
  · have := congr_arg_heq (fun z : Below IsBaseOp (op X) => z.hom.unop) h
    exact Subtype.ext (congrArg some (toModule_injective X (eq_of_heq this)))

/-- An arrow between cells is an identity. -/
theorem cell_hom {c c' : CellAt X} (k : cell X c ⟶ cell X c') :
    c = c' ∧ ∀ k' : cell X c ⟶ cell X c', k' = k := by
  have hend : ∀ h : module.{u} ⟶ module, h = 𝟙 _ := fun h => by
    obtain ⟨i, rfl⟩ := exists_eq_toModule h
    obtain ⟨j, hj⟩ := exists_eq_toModule (𝟙 module.{u})
    rw [hj, Subtype.ext (Subsingleton.elim (α := Fin 1) i.1 j.1)]
  rcases c with ⟨_ | i, hc⟩ <;> rcases c' with ⟨_ | j, hc'⟩
  · exact ⟨rfl, fun k' => underHom_ext
      ((existsUnique_toDrop (isAlgebra_dropObj X) (toDrop X)).unique
        (underHom_comm k') (underHom_comm k))⟩
  · refine absurd ?_ (not_isNull_toDrop (hc rfl))
    have hk : toModule X j ≫ k.left.hom.unop = toDrop X := underHom_comm k
    exact hk ▸ isNull_module_comp (isAlgebra_dropObj X) _ _
  · exact (false_of_hom_module (isAlgebra_dropObj X) k.left.hom.unop).elim
  · have hk : toModule X j ≫ k.left.hom.unop = toModule X i := underHom_comm k
    have hji : toModule X j = toModule X i :=
      ((Category.comp_id _).symm.trans (congrArg (toModule X j ≫ ·)
        (hend k.left.hom.unop).symm)).trans hk
    exact ⟨Subtype.ext (congrArg some (toModule_injective X hji).symm),
      fun k' => underHom_ext ((hend _).trans (hend _).symm)⟩

/-- No arrow leads from a cell to the arrow to the empty family. -/
theorem isEmpty_cell_to_zero (c : CellAt X) : IsEmpty (cell X c ⟶ zeroUnder X) := by
  refine ⟨fun k => ?_⟩
  rcases c with ⟨_ | i, hc⟩
  · have hk : toEmpty X ≫ k.left.hom.unop = toDrop X := underHom_comm k
    exact not_isNull_toDrop (hc rfl) (hk ▸ isNull_comp (isAlgebra_dropObj X) _ _)
  · exact false_of_hom_module isAlgebra_empty k.left.hom.unop

end FieldTheoryResults.DefectTriple.NonAbsorbing

end
