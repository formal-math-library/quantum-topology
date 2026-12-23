/-
The embeddings that attach discs along a collar and the isotopies between their composites.
-/
import Canon.Lemmas.FactorizationHomology.CollarPush
import Canon.Lemmas.InfinityCat.OperadicNerveMember

/-!
# Discs attached along a collar

A collar of a surface `S` marks an interval of its boundary.  This file gives the embeddings
and isotopies by which factorization homology of `S` is a module category over that of the
disc.

## Main definitions

* `Mfld2Op.attachHom c hc`: the attaching morphism of the collar, from `S` and a plane to `S`.
* `Mfld2Op.attachMulHom S`, `Mfld2Op.attachLeftHom c hc`, `Mfld2Op.besideDiskHom S`: the
  morphisms to the family of `S` and a plane that multiply two discs, attach the first of two
  discs, and place `S` beside an empty disc.
* `Mfld2Op.attachAssocPath c hc`, `Mfld2Op.attachUnitPath c hc`: the associativity and unit
  isotopies of the attachment.
-/

universe u

open scoped Manifold ContDiff Topology
open CategoryTheory Opposite
open InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology

namespace Mfld2Op

open IncreasingMap

variable {S : Surface.{u} false}

/-! ### The disc attached along the collar -/

/-- The attaching morphism of a collar `c` of `S`: the morphism from the family of `S` and a
plane to `S` that pushes `S` away from the end of the collar, by the squeeze map in the first
coordinate of the collar, and embeds the plane in the part of the collar that this leaves
free, by `(x, y) ↦ (exp x + 2, y)` in the coordinates of the collar.

See more: cooke-excision-skein-categories p.33
Convention: the surface with a marked boundary interval is represented by its interior `S` with a collar of the interval, an embedding of the plane that is proper in `S` at the end `x = +∞`, where the interval lies. -/
def attachHom (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c) :
    withDisk S ⟶ single S :=
  pushHom₂ c hc squeeze fixesNonpos_squeeze beyond squeeze_lt_beyond

/-- The components of the multiplication of two discs next to a surface. -/
def mulComponent (S : Surface.{u} false) :
    ∀ i : Fin 3, (withTwoDisks S).2 i ⟶ (withDisk S).2 (![0, 1, 1] i)
  | 0 => 𝟙 S
  | 1 => Surface.planeProd negExp IncreasingMap.id
  | 2 => Surface.planeProd exp IncreasingMap.id

/-- The embeddings `planeProd a b` and `planeProd a' b'` of the plane in itself have disjoint images
when no value of `a` is a value of `a'`. -/
theorem forget_map_planeProd_ne {a b a' b' : IncreasingMap} (h : ∀ x y, a x ≠ a' y)
    (x x' : Surface.plane.{u} false) :
    (Surface.forget false).map (Surface.planeProd a b) x ≠
      (Surface.forget false).map (Surface.planeProd a' b') x' :=
  fun e => Set.disjoint_left.1 (Surface.disjoint_range_planeProd_of_fst (b := b) (b' := b') h)
    ⟨x, rfl⟩ ⟨x', e.symm⟩

/-- Points of different members of the family of `S` and two planes have different images under the
components of the multiplication of two discs next to `S`. -/
theorem mulComponent_ne (S : Surface.{u} false) (i i' : Fin 3) (hii' : i < i')
    (x : (Surface.forget false).obj ((withTwoDisks S).2 i))
    (x' : (Surface.forget false).obj ((withTwoDisks S).2 i')) :
    (⟨![0, 1, 1] i, (Surface.forget false).map (mulComponent S i) x⟩ :
      Σ j, (Surface.forget false).obj ((withDisk S).2 j)) ≠
        ⟨![0, 1, 1] i', (Surface.forget false).map (mulComponent S i') x'⟩ := by
  rcases Disk2Op.fin_three_lt hii' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Fam.sigma_mk_ne_of_fst (show (0 : Fin 2) ≠ 1 by decide) _ _
  · exact Fam.sigma_mk_ne_of_fst (show (0 : Fin 2) ≠ 1 by decide) _ _
  · exact Fam.sigma_mk_ne (forget_map_planeProd_ne
      (fun x y => ((negExp_neg x).trans (exp_pos y)).ne) x x')

/-- The multiplication of two discs next to a surface: the morphism from the family of `S`
and two planes to the family of `S` and a plane that keeps `S` and embeds the two planes in
the plane as the left and the right half-plane.

See more: standard notion (an auxiliary morphism: the product of two discs placed beside a surface that it keeps)
Convention: the product of two discs embeds the first as the left and the second as the right half-plane. -/
def attachMulHom (S : Surface.{u} false) : withTwoDisks S ⟶ withDisk S :=
  Fam.Hom.ofIndexed ![0, 1, 1] (mulComponent S) (fun _ => Surface.injective_forget_false_map _)
    (mulComponent_ne S)

/-- The components of the attachment of the first of two discs to a surface. -/
def attachLeftComponent (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c) :
    ∀ i : Fin 3, (withTwoDisks S).2 i ⟶ (withDisk S).2 (![0, 0, 1] i)
  | 0 => Surface.push c hc squeeze fixesNonpos_squeeze
  | 1 => Surface.planeProd beyond IncreasingMap.id ≫ c
  | 2 => 𝟙 _

/-- Points of different members of the family of `S` and two planes have different images under the
components of the attachment of the first of two discs to `S`. -/
theorem attachLeftComponent_ne (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c)
    (i i' : Fin 3) (hii' : i < i')
    (x : (Surface.forget false).obj ((withTwoDisks S).2 i))
    (x' : (Surface.forget false).obj ((withTwoDisks S).2 i')) :
    (⟨![0, 0, 1] i, (Surface.forget false).map (attachLeftComponent c hc i) x⟩ :
      Σ j, (Surface.forget false).obj ((withDisk S).2 j)) ≠
        ⟨![0, 0, 1] i', (Surface.forget false).map (attachLeftComponent c hc i') x'⟩ := by
  rcases Disk2Op.fin_three_lt hii' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Fam.sigma_mk_ne (Surface.forget_map_push_ne c hc fixesNonpos_squeeze
      (fun x y => (squeeze_lt_beyond x y).ne) x x')
  · exact Fam.sigma_mk_ne_of_fst (show (0 : Fin 2) ≠ 1 by decide) _ _
  · exact Fam.sigma_mk_ne_of_fst (show (0 : Fin 2) ≠ 1 by decide) _ _

/-- The attachment of the first of two discs: the morphism from the family of `S` and two
planes to the family of `S` and a plane that attaches the first plane to `S` along the collar
and keeps the second.

See more: standard notion (an auxiliary morphism: one disc attached, the other kept beside the surface)
Convention: of the two discs the first is attached first. -/
def attachLeftHom (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c) :
    withTwoDisks S ⟶ withDisk S :=
  Fam.Hom.ofIndexed _ (attachLeftComponent c hc)
    (fun _ => Surface.injective_forget_false_map _) (attachLeftComponent_ne c hc)

/-- The morphism from the one-member family of `S` to the family of `S` and a plane that is the
identity on `S` and puts nothing in the plane: it places `S` beside an empty disc.

See more: standard notion (the inclusion of a member in a finite family of surfaces) -/
abbrev besideDiskHom (S : Surface.{u} false) : single S ⟶ withDisk S :=
  Fam.memberIncl (withDisk S) 0

/-! ### Associativity and unit of the attachment -/

/-- At every time `t` of the associativity isotopy the pushed surface, the first disc and the
second disc lie one beyond the other in the collar. -/
theorem attachAssoc_lt (t : unitInterval) (x y : ℝ) :
    mix t squeeze (squeeze.comp squeeze) x <
        mix t (negExp.comp beyond) (beyond.comp squeeze) y ∧
      mix t (negExp.comp beyond) (beyond.comp squeeze) x < mix t (exp.comp beyond) beyond y :=
  ⟨(mix_lt (t := t) (a := squeeze) (b := squeeze.comp squeeze) (squeeze_lt x)
    (squeeze.strictMono (squeeze_lt x))).trans
    (lt_mix (t := t) (a := negExp.comp beyond) (b := beyond.comp squeeze)
      (two_lt_beyond (negExp y)) (squeeze.strictMono (two_lt_beyond y))),
    (mix_lt (t := t) (a := negExp.comp beyond) (b := beyond.comp squeeze) (negExp_comp_beyond_lt x)
      (squeeze_lt (beyond x))).trans
      (lt_mix (t := t) (a := exp.comp beyond) (b := beyond) (lt_exp_comp_beyond y)
        (two_lt_beyond y))⟩

/-- Multiplying two discs and attaching the result embeds the two planes in the free part of
the collar, the second beyond the first. -/
theorem attachMulHom_comp_attachHom (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c) :
    attachMulHom S ≫ attachHom c hc =
      pushHom₃ c hc squeeze fixesNonpos_squeeze (negExp.comp beyond) (exp.comp beyond)
        (lt_of_mix_lt_mix₀ fun t x y => (attachAssoc_lt t x y).1)
        (lt_of_mix_lt_mix₀ fun t x y => (attachAssoc_lt t x y).2) :=
  Fam.Hom.ofIndexed_comp_eq (X := withTwoDisks S) (Y := withDisk S) (Z := single S)
    ![0, 1, 1] (mulComponent S) (fun _ => Surface.injective_forget_false_map _) (mulComponent_ne S)
    (fun _ => 0) (pushComponent₂ c hc squeeze fixesNonpos_squeeze beyond)
    (fun _ => Surface.injective_forget_false_map _)
    (pushComponent₂_ne c hc squeeze fixesNonpos_squeeze beyond squeeze_lt_beyond)
    (pushComponent₃ c hc squeeze fixesNonpos_squeeze (negExp.comp beyond) (exp.comp beyond))
    (fun _ => Surface.injective_forget_false_map _)
    (pushComponent₃_ne c hc squeeze fixesNonpos_squeeze (negExp.comp beyond) (exp.comp beyond)
      (lt_of_mix_lt_mix₀ fun t x y => (attachAssoc_lt t x y).1)
      (lt_of_mix_lt_mix₀ fun t x y => (attachAssoc_lt t x y).2)) fun i => by
      fin_cases i
      · exact Category.id_comp _
      · exact (Category.assoc _ _ _).symm
      · exact (Category.assoc _ _ _).symm

/-- Attaching two discs one after the other pushes the surface twice and the first disc
once. -/
theorem attachLeftHom_comp_attachHom (c : Surface.plane.{u} false ⟶ S)
    (hc : Surface.IsProperAtEnd c) :
    attachLeftHom c hc ≫ attachHom c hc =
      pushHom₃ c hc (squeeze.comp squeeze) (fixesNonpos_squeeze.comp fixesNonpos_squeeze)
        (beyond.comp squeeze) beyond
        (lt_of_mix_lt_mix₁ fun t x y => (attachAssoc_lt t x y).1)
        (lt_of_mix_lt_mix₁ fun t x y => (attachAssoc_lt t x y).2) :=
  Fam.Hom.ofIndexed_comp_eq (X := withTwoDisks S) (Y := withDisk S) (Z := single S)
    ![0, 0, 1] (attachLeftComponent c hc) (fun _ => Surface.injective_forget_false_map _)
    (attachLeftComponent_ne c hc)
    (fun _ => 0) (pushComponent₂ c hc squeeze fixesNonpos_squeeze beyond)
    (fun _ => Surface.injective_forget_false_map _)
    (pushComponent₂_ne c hc squeeze fixesNonpos_squeeze beyond squeeze_lt_beyond)
    (pushComponent₃ c hc (squeeze.comp squeeze)
      (fixesNonpos_squeeze.comp fixesNonpos_squeeze) (beyond.comp squeeze) beyond)
    (fun _ => Surface.injective_forget_false_map _)
    (pushComponent₃_ne c hc (squeeze.comp squeeze)
      (fixesNonpos_squeeze.comp fixesNonpos_squeeze) (beyond.comp squeeze) beyond
      (lt_of_mix_lt_mix₁ fun t x y => (attachAssoc_lt t x y).1)
      (lt_of_mix_lt_mix₁ fun t x y => (attachAssoc_lt t x y).2)) fun i => by
      fin_cases i
      · exact Surface.push_comp c hc squeeze squeeze fixesNonpos_squeeze fixesNonpos_squeeze
      · exact (Category.assoc _ _ _).trans
          ((congrArg (Surface.planeProd beyond IncreasingMap.id ≫ ·)
            (Surface.comp_push c hc squeeze fixesNonpos_squeeze)).trans
              (Category.assoc _ _ _).symm)
      · exact Category.id_comp _

/-- Two discs attached along the collar one after the other. -/
def attachTwiceHom (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c) :
    withTwoDisks S ⟶ single S :=
  attachLeftHom c hc ≫ attachHom c hc

/-- The associativity isotopy of the attachment: the straight path from the morphism that
multiplies two discs and attaches the result to the morphism that attaches the two discs one
after the other.

See more: standard notion (an auxiliary path of embeddings: the straight isotopy between two ways of attaching two discs)
Convention: the isotopy is linear in the coordinates of the collar. -/
def attachAssocPath (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c) :
    Path (attachMulHom S ≫ attachHom c hc) (attachTwiceHom c hc) :=
  (pushPath₃ c hc squeeze (squeeze.comp squeeze) fixesNonpos_squeeze
    (fixesNonpos_squeeze.comp fixesNonpos_squeeze) (negExp.comp beyond) (beyond.comp squeeze)
    (exp.comp beyond) beyond (fun t x y => (attachAssoc_lt t x y).1)
    (fun t x y => (attachAssoc_lt t x y).2)).cast
      (attachMulHom_comp_attachHom c hc) (attachLeftHom_comp_attachHom c hc)

/-- The identity of the one-member family of `S` is the morphism that pushes `S` by the identity
map. -/
theorem id_eq_pushHom₁ (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c) :
    𝟙 (single S) = pushHom₁ c hc IncreasingMap.id fixesNonpos_id :=
  Subtype.ext (funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact congrArg (fun m => (Sum.inr ⟨0, m⟩ : Fam.Component (single S) (single S) 0))
      (Surface.push_id c hc).symm)

/-- Attaching the empty disc to `S` along the collar is the morphism that pushes `S` by the squeeze
map. -/
theorem besideDiskHom_comp_attachHom (c : Surface.plane.{u} false ⟶ S)
    (hc : Surface.IsProperAtEnd c) :
    besideDiskHom S ≫ attachHom c hc = pushHom₁ c hc squeeze fixesNonpos_squeeze :=
  Fam.Hom.ofIndexed_comp_eq (X := single S) (Y := withDisk S) (Z := single S)
    (fun _ => 0) (fun _ => 𝟙 S) (fun _ => Surface.injective_forget_false_map _)
    (fun _ _ h => absurd h fin_one_not_lt) (fun _ => 0)
    (pushComponent₂ c hc squeeze fixesNonpos_squeeze beyond)
    (fun _ => Surface.injective_forget_false_map _)
    (pushComponent₂_ne c hc squeeze fixesNonpos_squeeze beyond squeeze_lt_beyond)
    (fun _ => Surface.push c hc squeeze fixesNonpos_squeeze)
    (fun _ => Surface.injective_forget_false_map _) (fun _ _ h => absurd h fin_one_not_lt)
    fun _ => Category.id_comp _

/-- The empty disc attached along the collar. -/
def attachEmptyHom (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c) :
    single S ⟶ single S :=
  besideDiskHom S ≫ attachHom c hc

/-- The unit isotopy of the attachment: the straight path from the identity of `S` to the
morphism that attaches the empty disc, which pushes `S` away from the end of the collar.

See more: standard notion (an auxiliary path of embeddings: the straight isotopy from the identity to the push off the interval)
Convention: the isotopy is linear in the coordinates of the collar. -/
def attachUnitPath (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c) :
    Path (𝟙 (single S)) (attachEmptyHom c hc) :=
  (pushPath₁ c hc IncreasingMap.id squeeze fixesNonpos_id fixesNonpos_squeeze).cast
    (id_eq_pushHom₁ c hc) (besideDiskHom_comp_attachHom c hc)

end Mfld2Op

end FactorizationHomology

end
