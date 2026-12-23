import Canon.AlgebraicTopology.Theta.FlaggedTangle

universe u v w w'

open CategoryTheory Opposite Simplicial

namespace CategoryTheory.FramedTangleCategory.FlaggedSanity

/-- The classifying space of an empty category is empty. -/
lemma isEmpty_toTop_nerve (C : Type w) [Category.{w'} C] [IsEmpty C] :
    IsEmpty (SSet.toTop.obj (nerve C)) := by
  let φ : nerve C ⟶ TopCat.toSSet.obj (TopCat.of PEmpty) :=
    { app := fun _ => TypeCat.ofHom fun x => isEmptyElim (show ComposableArrows C _ from x).left
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun x =>
        isEmptyElim (show ComposableArrows C _ from x).left }
  let f := (sSetTopAdj.homEquiv _ _).symm φ
  exact ⟨fun x => (f x).elim⟩

/-- An object of a category gives a point of its classifying space. -/
lemma nonempty_toTop_nerve {C : Type w} [Category.{w'} C] (c : C) :
    Nonempty (SSet.toTop.obj (nerve C)) := by
  let s := (sSetTopAdj.unit.app (nerve C)).app (op ⦋0⦌) (ComposableArrows.mk₀ c)
  exact ⟨TopCat.toSSetObjEquiv _ _ s (Classical.arbitrary _)⟩

variable {M : Type u} [Category.{v} M] {n k : ℕ} {N : Type w} [Category.{w'} N]

/-- A tangle `ℝᵏ → W ↪ U ⟨T⟩` (closed creation, then embedding) in the manifold of the cell `T`
gives a point of the value of the flagged tangle category on `T`. -/
theorem nonempty_flagged_obj_of_tangle {W₁ W₂ : MorphismProperty M} {R W : M}
    (j : (Theta.ZeroPointed (n + k))ᵒᵖ ⥤ N) (U : N ⥤ M) (T : (Theta.ZeroPointed (n + k))ᵒᵖ)
    (f : R ⟶ W) (g : W ⟶ U.obj (j.obj T)) (hf : W₁ f) (hg : W₂ g) :
    Nonempty ((flagged W₁ W₂ R j U).obj T) :=
  nonempty_toTop_nerve (CostructuredArrow.mk (Y := (⟨Arrow.mk
    (Under.homMk g rfl : Under.mk f ⟶ Under.mk (f ≫ g)), hf, hg⟩ :
      FramedTangleCategory W₁ W₂ R)) (𝟙 (U.obj (j.obj T))))

/-- If `ℝᵏ` does not map to the manifold `U ⟨T⟩`, the value on the cell `T` is empty. -/
theorem isEmpty_flagged_obj_of_isEmpty_hom (W₁ W₂ : MorphismProperty M) (R : M)
    (j : (Theta.ZeroPointed (n + k))ᵒᵖ ⥤ N) (U : N ⥤ M) (T : (Theta.ZeroPointed (n + k))ᵒᵖ)
    (h : IsEmpty (R ⟶ U.obj (j.obj T))) : IsEmpty ((flagged W₁ W₂ R j U).obj T) := by
  have : IsEmpty (CostructuredArrow (forget W₁ W₂ R) (U.obj (j.obj T))) :=
    ⟨fun c => h.false (c.left.obj.right.hom ≫ c.hom)⟩
  exact isEmpty_toTop_nerve (CostructuredArrow (forget W₁ W₂ R) (U.obj (j.obj T)))

/-- Remark 3.11 (corepresentability by `ℝᵏ`) carried through the composite of Corollary 3.12, at
the level of π₀-nonemptiness: with no constraint on closed creations and embeddings, the value on
a cell `T` is nonempty iff `ℝᵏ` maps to `U ⟨T⟩`, the solidly framed manifold of the cell. -/
theorem nonempty_flagged_obj_top_iff (R : M) (j : (Theta.ZeroPointed (n + k))ᵒᵖ ⥤ N)
    (U : N ⥤ M) (T : (Theta.ZeroPointed (n + k))ᵒᵖ) :
    Nonempty ((flagged ⊤ ⊤ R j U).obj T) ↔ Nonempty (R ⟶ U.obj (j.obj T)) := by
  refine ⟨fun ⟨x⟩ => ?_, fun ⟨f⟩ =>
    nonempty_flagged_obj_of_tangle j U T f (𝟙 _) trivial trivial⟩
  by_contra h
  exact (isEmpty_flagged_obj_of_isEmpty_hom ⊤ ⊤ R j U T (not_nonempty_iff.mp h)).false x

/-- The same on the underlying presheaf: its value on a cell `T ∈ Θ_{n+k}` is nonempty iff `ℝᵏ`
maps to the manifold `U ⟨T⟩` of `T` regarded in `Θ_{n+k,∅}`. -/
theorem nonempty_underlying_obj_top_iff (R : M) (j : (Theta.ZeroPointed (n + k))ᵒᵖ ⥤ N)
    (U : N ⥤ M) (T : Theta (n + k)) :
    Nonempty ((underlying ⊤ ⊤ R j U).obj (op T)) ↔
      Nonempty (R ⟶ U.obj (j.obj (op (WithZeroObject.of T)))) :=
  nonempty_flagged_obj_top_iff R j U (op (WithZeroObject.of T))

/-- The pointing is that of a zero object: the zero endomorphism `c₀ → ∅ → c₀` of the `0`-cell
acts on the space of objects by sending every object `x` to the base point of the image of `x`
in the value on `∅`. (A pointing chosen otherwise than along `c₀ → ∅` fails this.) -/
theorem flagged_map_zero_apply (W₁ W₂ : MorphismProperty M) (R : M)
    (j : (Theta.ZeroPointed (n + k))ᵒᵖ ⥤ N) (U : N ⥤ M)
    (x : Theta.objects (underlying W₁ W₂ R j U)) :
    (flagged W₁ W₂ R j U).map
        (show WithZeroObject.of (Theta.cell (n + k) 0 (Nat.zero_le _)) ⟶
          WithZeroObject.of (Theta.cell (n + k) 0 (Nat.zero_le _)) from none).op x =
      basepoint W₁ W₂ R j U ((flagged W₁ W₂ R j U).map
        (show WithZeroObject.zero ⟶ WithZeroObject.of (Theta.cell (n + k) 0 (Nat.zero_le _))
          from PUnit.unit).op x) := by
  have e : (show WithZeroObject.of (Theta.cell (n + k) 0 (Nat.zero_le _)) ⟶
        WithZeroObject.of (Theta.cell (n + k) 0 (Nat.zero_le _)) from none) =
      (show WithZeroObject.of (Theta.cell (n + k) 0 (Nat.zero_le _)) ⟶ WithZeroObject.zero
        from PUnit.unit) ≫
      (show WithZeroObject.zero ⟶ WithZeroObject.of (Theta.cell (n + k) 0 (Nat.zero_le _))
        from PUnit.unit) := rfl
  rw [e, op_comp, Functor.map_comp]
  rfl

/-- The embeddings of the toy model: the steps `m ⟶ m + 1`. -/
def succStep : MorphismProperty ℕ := fun m m' _ => m' = m + 1

/-- The successor functor on `(ℕ, ≤)`, standing in for the forgetful functor `U`. -/
abbrev succFunctor : ℕ ⥤ ℕ := Monotone.functor (f := Nat.succ) fun _ _ h => Nat.succ_le_succ h

/-- The constant cell functor at `0 ∈ ℕ`, standing in for `⟨−⟩`. -/
abbrev constZero (m : ℕ) : (Theta.ZeroPointed m)ᵒᵖ ⥤ ℕ := (Functor.const _).obj 0

/-- In the toy model with `U` the identity, every cell goes to the manifold `0`, which carries no
tangle (every ambient manifold of a tangle is `≥ 1`): the value is empty on every cell. -/
theorem isEmpty_flagged_id (m : ℕ) (T : (Theta.ZeroPointed (0 + m))ᵒᵖ) :
    IsEmpty ((flagged ⊤ succStep (0 : ℕ) (constZero (0 + m)) (𝟭 ℕ)).obj T) := by
  have : IsEmpty (CostructuredArrow (forget ⊤ succStep (0 : ℕ)) 0) := by
    refine ⟨fun c => ?_⟩
    have h₁ : c.left.obj.right.right ≤ 0 := leOfHom c.hom
    have h₂ : c.left.obj.right.right = c.left.obj.left.right + 1 := c.left.property.2
    omega
  exact isEmpty_toTop_nerve (CostructuredArrow (forget ⊤ succStep (0 : ℕ)) 0)

/-- In the same toy model with `U` the successor, every cell goes to the manifold `1`, which
carries the tangle `0 → 0 ↪ 1`: the value is nonempty on every cell. Together with
`isEmpty_flagged_id`, the forgetful functor `U` of the composite is not skipped. -/
theorem nonempty_flagged_succ (m : ℕ) (T : (Theta.ZeroPointed (0 + m))ᵒᵖ) :
    Nonempty ((flagged ⊤ succStep (0 : ℕ) (constZero (0 + m)) succFunctor).obj T) :=
  nonempty_flagged_obj_of_tangle (W₁ := ⊤) (W₂ := succStep) (constZero (0 + m)) succFunctor T
    (𝟙 (0 : ℕ)) (homOfLE zero_le_one) trivial rfl

/-- The underlying presheaf of the toy model with `U` the successor has a nonempty space of
objects, and with `U` the identity an empty one. -/
theorem underlying_objects_toy (m : ℕ) :
    Nonempty (Theta.objects (underlying ⊤ succStep (0 : ℕ) (constZero (0 + m)) succFunctor)) ∧
      IsEmpty (Theta.objects (underlying ⊤ succStep (0 : ℕ) (constZero (0 + m)) (𝟭 ℕ))) :=
  ⟨nonempty_flagged_succ m (op (WithZeroObject.of (Theta.cell (0 + m) 0 (Nat.zero_le _)))),
    isEmpty_flagged_id m (op (WithZeroObject.of (Theta.cell (0 + m) 0 (Nat.zero_le _))))⟩

/-- In the toy model with `U` the successor, the value on the zero object is nonempty, so the
flagged tangle category can be pointed. -/
theorem nonempty_flagged_zero_toy (m : ℕ) :
    Nonempty ((flagged ⊤ succStep (0 : ℕ) (constZero (0 + m)) succFunctor).obj
      (op WithZeroObject.zero)) :=
  nonempty_flagged_succ m (op WithZeroObject.zero)

/-- In the toy model the cell functor is constant, so the map `c₀ → ∅` goes to an identity and
the base point of a point `e` of the value on `∅` is `e` itself (both values are the moduli space
of tangles in the manifold `1`). -/
theorem basepoint_toy (m : ℕ)
    (e : (flagged ⊤ succStep (0 : ℕ) (constZero (0 + m)) succFunctor).obj
      (op WithZeroObject.zero)) :
    basepoint ⊤ succStep (0 : ℕ) (constZero (0 + m)) succFunctor e = e := by
  change ((classifyingFunctor ⊤ succStep (0 : ℕ)).map (succFunctor.map (𝟙 (0 : ℕ)))) e = e
  rw [Functor.map_id, Functor.map_id]
  rfl

end CategoryTheory.FramedTangleCategory.FlaggedSanity
