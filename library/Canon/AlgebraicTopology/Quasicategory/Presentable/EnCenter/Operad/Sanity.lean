import Canon.AlgebraicTopology.Quasicategory.Presentable.EnCenter
import Canon.Lemmas.ComplementaryLemmas.FiniteSetOperad.LittleCubesNerve
import Canon.Lemmas.ComplementaryLemmas.FiniteSetOperad.OfUnreduced

/-!
# Tests for topological operads with sets of inputs

The commutative operad has the based maps as operators.  The operad whose inputs carry labels shows
that relabelling can change an operation and that composition matches the fibres correctly.  The
operators of every operad compose associatively.  Without an operation that has one input there is
no operad.  The little cubes form an operad, and its ∞-category is the ∞-operad of little cubes.
Every operad whose inputs are numbered comes from one with sets of inputs.
-/

namespace EnCenterSanity

open CategoryTheory

/-- The space of operators `J_∗ → ⟨0⟩` has at most one point (one map, an empty product). -/
theorem subsingleton_operators_zero (F : TopCat.OperadData) (m : ℕ) :
    Subsingleton (F.Operators m 0) := by
  refine ⟨fun ⟨f, x⟩ ⟨g, y⟩ => ?_⟩
  obtain rfl : f = g := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun _ =>
    Subsingleton.elim (α := Option (Fin 0)) _ _))
  obtain rfl : x = y :=
    funext fun i => absurd (Subsingleton.elim (α := Option (Fin 0)) i.1 none) i.2
  rfl

/-- The commutative operad: every `F(S)` a point. -/
def comm : TopCat.OperadData where
  ops _ := TopCat.of PUnit
  relabel _ := ContinuousMap.const _ PUnit.unit
  one := PUnit.unit
  comp _ _ _ := PUnit.unit
  continuous_comp _ := continuous_const
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  relabel_comp _ _ _ _ _ := rfl
  one_comp _ := rfl
  comp_one _ := rfl
  comp_assoc _ _ _ _ _ := rfl

/-- For the commutative operad the operators `⟨m⟩ → ⟨n⟩` are exactly the based maps. -/
theorem nonempty_operators_comm_equiv (m n : ℕ) :
    Nonempty (comm.Operators m n ≃ (FinPointed.of m ⟶ FinPointed.of n)) :=
  ⟨{ toFun := Sigma.fst, invFun := fun f => ⟨f, fun _ => PUnit.unit⟩,
     left_inv := fun _ => rfl, right_inv := fun _ => rfl }⟩

/-- The labelling operad: `F(S) = Bool^S`, discrete; relabelling transports labels, and `γ_φ`
labels `s` by the XOR of the outer label of `φ s` and the inner label of `s` in its fibre. -/
def labelling : TopCat.OperadData where
  ops S _ := TopCat.of (S → Bool)
  relabel e := ⟨fun g => g ∘ e.symm, continuous_of_discreteTopology⟩
  one := fun _ => false
  comp φ c d s := xor (c (φ s)) (d (φ s) ⟨s, rfl⟩)
  continuous_comp _ := continuous_of_discreteTopology
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  relabel_comp {_ _ _ _ _ _ _ _ φ φ'} e f h x y := funext fun s => by
    have key (t) (ht : φ (e.symm s) = t) : xor (x (φ (e.symm s))) (y _ ⟨e.symm s, rfl⟩) =
        xor (x t) (y t ⟨e.symm s, ht⟩) := by subst ht; rfl
    exact key _ (f.eq_symm_apply.2 ((h _).symm.trans (congrArg φ' (e.apply_symm_apply s))))
  one_comp _ := funext fun _ => Bool.false_xor _
  comp_one _ := funext fun _ => Bool.xor_false _
  comp_assoc _ _ _ _ _ := funext fun _ => Bool.xor_assoc _ _ _

/-- Relabelling the inputs can change an operation: an operad has an action of the symmetric
groups. -/
theorem exists_relabel_ne : ∃ (F : TopCat.OperadData) (x : F.ops Bool),
    F.relabel (Equiv.swap false true) x ≠ x :=
  ⟨labelling, id, fun h => absurd (congrFun h true) (by decide)⟩

/-- An operad has a unit, so there is none without operations that have one input. -/
theorem not_exists_isEmpty_ops : ¬ ∃ F : TopCat.OperadData, IsEmpty (F.ops Unit) :=
  fun ⟨F, h⟩ => h.elim F.one

/-- For the labelling operad, `operatorComp x y` labels `j` over `k` by the XOR of `y`'s label of
`x j` over `k` and `x`'s label of `j` over `x j`: the fibres are reindexed correctly. -/
theorem operatorComp_labelling {l m n : ℕ} (x : labelling.Operators l m)
    (y : labelling.Operators m n) (k : {k : Option (Fin n) // k ≠ none})
    (j : {j // (x.1 ≫ y.1).hom.toFun j = k.1}) (hj : x.1.hom.toFun j.1 ≠ none) :
    (labelling.operatorComp x y).2 k j =
      xor (y.2 k ⟨x.1.hom.toFun j.1, j.2⟩) (x.2 ⟨x.1.hom.toFun j.1, hj⟩ ⟨j.1, rfl⟩) :=
  rfl

/-- The operators of an operad compose associatively. -/
theorem operatorComp_assoc (F : TopCat.OperadData) {l m n p : ℕ} (x : F.Operators l m)
    (y : F.Operators m n) (z : F.Operators n p) :
    F.operatorComp (F.operatorComp x y) z = F.operatorComp x (F.operatorComp y z) :=
  F.operatorComp_assoc x y z

/-- Example.  The disjoint little `k`-cubes labelled by a finite set form an operad.  Its operators
are the families of little cubes. -/
theorem nonempty_operators_littleCubes_homeomorph (k m n : ℕ) :
    Nonempty ((ComplementaryLemmas.FiniteSetOperad.littleCubes k).Operators m n ≃ₜ
      InfinityCat.CubeFam.Hom k m n) :=
  ⟨ComplementaryLemmas.FiniteSetOperad.operatorsHomeomorph k m n⟩

/-- The ∞-category of the operad of little cubes is the ∞-operad of little cubes. -/
theorem nonempty_nerve_littleCubes_iso (k : ℕ) :
    Nonempty ((ComplementaryLemmas.FiniteSetOperad.littleCubes k).nerve ≅
      InfinityCat.LittleCubesOperad k) :=
  ⟨ComplementaryLemmas.FiniteSetOperad.nerveIso k⟩

/-- Every topological operad with numbered inputs comes from one with sets of inputs: its operations
with `n` inputs are those labelled by `Fin n`, up to homeomorphisms that respect the unit,
relabelling and composition. -/
theorem exists_isHomeomorph_toUnreduced (P : UnreducedOperad.{0}) :
    ∃ (F : TopCat.OperadData)
      (φ : UnreducedOperad.Hom P (ComplementaryLemmas.FiniteSetOperad.toUnreduced F)),
      ∀ n, IsHomeomorph (φ.app n) :=
  ⟨_, ComplementaryLemmas.FiniteSetOperad.toUnreducedOfUnreduced P,
    ComplementaryLemmas.FiniteSetOperad.isHomeomorph_toUnreducedOfUnreduced P⟩

end EnCenterSanity
