import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule

namespace LMAssocWidening

open CategoryTheory

/-- The associative operad `Assoc` as a colored operad: a single colour, the operations on a
finite set `I` the linear orderings of `I` (written as the lists of the elements of `I` in order,
each exactly once), the identity the one-point ordering, bijections acting by transport of the
ordering, and composition the block substitution `ω = j₁ < ⋯ < jₖ`, `φⱼ` ↦ `φ_{j₁} < ⋯ < φ_{jₖ}`.
See more: Lurie, Higher Algebra, Definition 4.1.1.1.
Catalogue: ht-con-the-forgetful-map-of-colored-operads-lm-assoc. -/
def assocOperad : ColoredOperad.{0, 0} where
  Color := PUnit
  Mul := fun I _ _ _ => {l : List I // l.Nodup ∧ ∀ i, i ∈ l}
  str :=
    { relabel := fun {I I'} _ _ {X Y} e φ => ⟨φ.1.map e.symm, φ.2.1.map e.symm.injective,
        fun i => List.mem_map.2 ⟨e i, φ.2.2 _, e.symm_apply_apply i⟩⟩
      id := fun _ => ⟨[PUnit.unit], List.nodup_singleton _, fun _ => List.mem_singleton.2 rfl⟩
      comp := fun {J} _ {I} _ {X Y Z} φ ω =>
        ⟨ω.1.flatMap fun j => (φ j).1.map (Sigma.mk j), by
          refine List.nodup_flatMap.2 ⟨fun j _ => (φ j).2.1.map sigma_mk_injective,
            ω.2.1.imp fun hab x hx hy => ?_⟩
          obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
          obtain ⟨_, -, h⟩ := List.mem_map.1 hy
          exact hab (congrArg Sigma.fst h).symm,
        fun x => List.mem_flatMap.2 ⟨x.1, ω.2.2 _, List.mem_map.2 ⟨x.2, (φ x.1).2.2 _, rfl⟩⟩⟩
      relabel_refl := fun φ => Subtype.ext (List.map_id _)
      relabel_trans := fun e f φ => Subtype.ext (by
        change (φ.1.map f.symm).map e.symm = φ.1.map (e.trans f).symm
        rw [List.map_map]; rfl)
      id_comp := fun ω => Subtype.ext (by
        change ω.1.flatMap (fun j => [⟨j, PUnit.unit⟩]) = ω.1.map (Equiv.sigmaPUnit _).symm
        induction ω.1 with
        | nil => rfl
        | cons j l ih => rw [List.flatMap_cons, List.map_cons, ih]; rfl)
      comp_id := fun φ => Subtype.ext (List.flatMap_singleton _ _)
      comp_assoc := fun φ χ ω => Subtype.ext (by
        simp only [List.map_flatMap, List.flatMap_assoc, List.flatMap_map, List.map_map,
          Function.comp_def]
        rfl)
      comp_relabel_outer := fun {J J'} _ _ {I} _ {X Y Z} e φ ω => Subtype.ext (by
        change (ω.1.map e.symm).flatMap (fun j' => (φ (e j')).1.map (Sigma.mk j')) =
          (ω.1.flatMap fun j => (φ j).1.map (Sigma.mk j)).map (Equiv.sigmaCongrLeft e).symm
        have key : ∀ (j₀ : J') (j : J), e j₀ = j → (φ (e j₀)).1.map (Sigma.mk j₀) =
            (φ j).1.map ((Equiv.sigmaCongrLeft e).symm ∘ Sigma.mk j) := by
          rintro j₀ _ rfl
          exact List.map_congr_left fun i _ =>
            ((Equiv.sigmaCongrLeft e).symm_apply_apply ⟨j₀, i⟩).symm
        simp only [List.map_flatMap, List.flatMap_map, List.map_map]
        exact List.flatMap_congr fun j _ => key _ _ (e.apply_symm_apply j))
      comp_relabel_inner := fun e φ ω => Subtype.ext (by
        simp only [List.map_flatMap, List.map_map]
        rfl) }

/-- The forgetful map of colored operads `LM → Assoc`: both colours `a`, `m` go to the one colour
of `Assoc`, and an operation of `LM` (a linear ordering of its inputs whose colours read `a⋯a` or
`a⋯am`) goes to the same linear ordering, now an operation of `Assoc`. It preserves identities,
the action of bijections and composition.
See more: Lurie, Higher Algebra, Remark 4.2.1.5.
Catalogue: ht-con-the-forgetful-map-of-colored-operads-lm-assoc. -/
def toAssocHom : ColoredOperad.Hom LM.operad assocOperad where
  obj _ := PUnit.unit
  map {I} _ {X Y} φ := LM.Mul.toAssoc (I := I) (X := X) (Y := Y) φ
  map_id _ := rfl
  map_relabel _ _ := rfl
  map_comp _ _ := rfl

/-- On operations the map of colored operads `LM → Assoc` is the module's `LM.Mul.toAssoc`: an
operation goes to its linear ordering.
See more: Lurie, Higher Algebra, Remark 4.2.1.5.
Catalogue: ht-con-the-forgetful-map-of-colored-operads-lm-assoc. -/
theorem toAssocHom_map_eq {I : Type} [Finite I] {X : I → LM.Color} {Y : LM.Color}
    (φ : LM.Mul I X Y) : toAssocHom.map (X := X) (Y := Y) φ = LM.Mul.toAssoc φ :=
  rfl

/-- The map `LM → Assoc` is injective on every set of operations `Mul_LM({Xᵢ}, Y)`: an operation
of `LM` is determined by its linear ordering.
See more: Lurie, Higher Algebra, Remark 4.2.1.5.
Catalogue: ht-con-the-forgetful-map-of-colored-operads-lm-assoc. -/
theorem toAssocHom_map_injective {I : Type} [Finite I] (X : I → LM.Color) (Y : LM.Color) :
    Function.Injective (toAssocHom.map (I := I) (X := X) (Y := Y)) :=
  fun _ _ h => by have h' := congrArg Subtype.val h; exact Subtype.ext h'

/-- Non-degeneracy: the two binary operations `0 < 1` and `1 < 0` of `LM` on two algebra inputs
go to two different operations of `Assoc`.
See more: Lurie, Higher Algebra, Remark 4.2.1.5.
Catalogue: ht-con-the-forgetful-map-of-colored-operads-lm-assoc. -/
theorem exists_toAssocHom_map_ne :
    ∃ φ ψ : LM.Mul (Fin 2) (fun _ => LM.Color.a) LM.Color.a,
      toAssocHom.map (X := fun _ => LM.Color.a) (Y := LM.Color.a) φ ≠
        toAssocHom.map (X := fun _ => LM.Color.a) (Y := LM.Color.a) ψ :=
  ⟨⟨[0, 1], by decide, by decide, 2, by decide⟩, ⟨[1, 0], by decide, by decide, 2, by decide⟩,
    fun h => by
      have h' := congrArg Subtype.val h
      change [(0 : Fin 2), 1] = [1, 0] at h'
      exact absurd h' (by decide)⟩

end LMAssocWidening
