import Canon.AlgebraicTopology.Quasicategory.Algebra.Associative
import Canon.AlgebraicTopology.Quasicategory.Operad.Bimodule
import Canon.Lemmas.ComplementaryLemmas.Operad.Retract.InertFunctors
import Canon.Lemmas.FurtherTheory.ConicalExcision.ContractibleTarget
import Canon.Lemmas.FurtherTheory.NerveCodiscreteHom

/-!
# A symmetric monoidal infinity-category with two objects over `⟨0⟩`

The nerve `N(Fin∗)` of the category of finite pointed sets is the trivial symmetric monoidal
infinity-category. Here its object `⟨0⟩` is replaced by two isomorphic ones. The result is
equivalent to `N(Fin∗)`, its underlying infinity-category is a point, and it has two algebras, which
agree on the object with one place and differ on the object without places.

## Main definitions

* `ComplementaryLemmas.TwoNullObjects.total`, `str`: the symmetric monoidal infinity-category.
* `ComplementaryLemmas.TwoNullObjects.algebra`: its two algebras.

## Main results

* `ComplementaryLemmas.TwoNullObjects.trivialFibrations_str`: the structure map is a trivial fibration.
* `ComplementaryLemmas.TwoNullObjects.modules_hom_ext`: bimodules are determined by their algebras.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite FurtherTheory SSet

noncomputable section

namespace ComplementaryLemmas.TwoNullObjects

/-- The simplices of `N(Fin∗)` with a label on each vertex: the vertex `⟨0⟩` has two labels, the
others have one. All vertices over `⟨0⟩` are isomorphic. -/
def total : (finPointedNerve.{0} ⊗ nerve (Codiscrete Bool)).Subcomplex :=
  SSet.fullSubcomplex _ fun v => v.1 = finStarVertex 0 ∨ CodiscreteTarget.val v.2 = false

/-- The structure map. -/
def str : (total : SSet.{0}) ⟶ finPointedNerve.{0} := total.ι ≫ fst _ _

/-- The label of a vertex. -/
def label (x : (total : SSet.{0}) _⦋0⦌) : Bool := CodiscreteTarget.val x.1.2

/-- Only the vertices over `⟨0⟩` have the second label. -/
theorem label_eq_false {x : (total : SSet.{0}) _⦋0⦌} (h : str.app _ x ≠ finStarVertex 0) :
    label x = false := by
  have hx := x.2 (𝟙 ⦋0⦌)
  rw [op_id, Functor.map_id_apply] at hx
  exact hx.resolve_left h

/-- A vertex is determined by its projection and its label. -/
theorem vertex_ext {x y : (total : SSet.{0}) _⦋0⦌} (h : str.app _ x = str.app _ y)
    (h' : label x = label y) : x = y :=
  Subtype.ext (Prod.ext h (CodiscreteTarget.val_injective h'))

variable {Z : SSet.{0}}

/-- A map is determined by its projection to `N(Fin∗)` and the labels over `⟨0⟩`. -/
theorem hom_ext {f g : Z ⟶ (total : SSet.{0})} (h : f ≫ str = g ≫ str)
    (h' : ∀ z, (f ≫ str).app _ z = finStarVertex 0 → label (f.app _ z) = label (g.app _ z)) :
    f = g := by
  refine (cancel_mono total.ι).1 (CartesianMonoidalCategory.hom_ext _ _ ?_
    (CodiscreteTarget.hom_ext fun z => ?_))
  · rw [Category.assoc, Category.assoc]
    exact h
  · change label (f.app _ z) = label (g.app _ z)
    by_cases hz : (f ≫ str).app _ z = finStarVertex 0
    · exact h' z hz
    · exact (label_eq_false hz).trans (label_eq_false fun e =>
        hz ((congrArg (fun t => t.app _ z) h).trans e)).symm

/-- The map with a given projection and given labels. -/
def ofLabels (p : Z ⟶ finPointedNerve.{0}) (φ : Z _⦋0⦌ → Bool)
    (h : ∀ z, p.app _ z = finStarVertex 0 ∨ φ z = false) : Z ⟶ (total : SSet.{0}) :=
  Subcomplex.lift (lift p (toNerveCodiscrete φ)) (by
    rintro n _ ⟨z, rfl⟩ f
    rw [← NatTrans.naturality_apply]
    exact (h _).imp id fun hz => (nerveEquiv_toNerveCodiscrete φ _).trans hz)

/-- The projection of the map with given labels. -/
theorem ofLabels_str (p : Z ⟶ finPointedNerve.{0}) (φ : Z _⦋0⦌ → Bool)
    (h : ∀ z, p.app _ z = finStarVertex 0 ∨ φ z = false) : ofLabels p φ h ≫ str = p :=
  (Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _)

/-- The labels of the map with given labels. -/
theorem label_ofLabels (p : Z ⟶ finPointedNerve.{0}) (φ : Z _⦋0⦌ → Bool)
    (h : ∀ z, p.app _ z = finStarVertex 0 ∨ φ z = false) (z : Z _⦋0⦌) :
    label ((ofLabels p φ h).app _ z) = φ z :=
  nerveEquiv_toNerveCodiscrete φ z

open Classical in
/-- The structure map is a trivial fibration: labels are chosen freely. -/
theorem trivialFibrations_str : trivialFibrations str := by
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {f g} sq => ?_⟩
  let φ (b : B _⦋0⦌) : Bool := if h : ∃ a, i.app _ a = b then label (f.app _ h.choose) else false
  have hφ (a : A _⦋0⦌) : φ (i.app _ a) = label (f.app _ a) := by
    have h : ∃ a', i.app _ a' = i.app _ a := ⟨a, rfl⟩
    exact (dif_pos h).trans (congrArg (fun t => label (f.app _ t))
      ((mono_iff_injective _).1 (inferInstance : Mono (i.app (op ⦋0⦌))) h.choose_spec))
  have h (b : B _⦋0⦌) : g.app _ b = finStarVertex 0 ∨ φ b = false := by
    by_cases hb : ∃ a, i.app _ a = b
    · obtain ⟨a, rfl⟩ := hb
      rw [hφ]
      by_cases ha : str.app _ (f.app _ a) = finStarVertex 0
      · exact Or.inl ((congrArg (fun t => t.app _ a) sq.w).symm.trans ha)
      · exact Or.inr (label_eq_false ha)
    · exact Or.inr (dif_neg hb)
  refine ⟨⟨ofLabels g φ h, hom_ext ?_ fun a _ => (label_ofLabels g φ h _).trans (hφ a),
    ofLabels_str g φ h⟩⟩
  rw [Category.assoc, ofLabels_str, sq.w]

/-- The vertices `⟨1⟩` and `⟨0⟩` differ. -/
theorem finStarVertex_one_ne : (finStarVertex 1 : finPointedNerve.{0} _⦋0⦌) ≠ finStarVertex 0 :=
  fun h => absurd (congrArg (fun v : finPointedNerve.{0} _⦋0⦌ => (show ℕ from v.down.obj 0)) h)
    Nat.one_ne_zero

/-- A map is determined by its projection when that is constant at `⟨1⟩`. -/
theorem hom_ext_of_one {f g : Z ⟶ (total : SSet.{0})} (hf : f ≫ str = const (finStarVertex 1))
    (hg : g ≫ str = const (finStarVertex 1)) : f = g :=
  hom_ext (hf.trans hg.symm) fun z hz => absurd
    ((congrArg (fun t : Z ⟶ finPointedNerve.{0} => t.app _ z) hf).symm.trans hz)
      finStarVertex_one_ne

/-- The underlying infinity-category lies over `⟨1⟩`. -/
theorem comp_fst_comp {X : SSet.{0}} (p : X ⟶ finPointedNerve.{0})
    (k : Z ⟶ underlyingCategory p) :
    (k ≫ pullback.fst _ _) ≫ p = const (finStarVertex 1) := by
  rw [Category.assoc, pullback.condition, ← Category.assoc, comp_const]

/-- The underlying infinity-category is a point. -/
def isTerminalUnderlying : IsTerminal (underlyingCategory str) :=
  IsTerminal.ofUniqueHom
    (fun Z => pullback.lift
      (ofLabels (const (finStarVertex 1)) (fun _ => false) fun _ => Or.inr rfl)
      (stdSimplex.isTerminalObj₀.from Z) (by rw [ofLabels_str, comp_const]))
    (fun Z m => pullback.hom_ext (hom_ext_of_one (comp_fst_comp str _) (comp_fst_comp str _))
      (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- The monoidal infinity-category. -/
abbrev monoidal : pullback str assProj.{0} ⟶ assNerve.{0} := pullback.snd _ _

/-- A map to the monoidal infinity-category over `⟨1⟩` is determined. -/
theorem monoidal_hom_ext {f g : Z ⟶ pullback str assProj.{0}}
    (hf : f ≫ monoidal ≫ assProj = const (finStarVertex 1))
    (hg : g ≫ monoidal ≫ assProj = const (finStarVertex 1)) : f = g := by
  refine pullback.hom_ext (hom_ext_of_one ?_ ?_)
    ((Retract.eq_const_of_comp_assProj _ ((Category.assoc _ _ _).trans hf)).trans
      (Retract.eq_const_of_comp_assProj _ ((Category.assoc _ _ _).trans hg)).symm)
  · rw [Category.assoc, pullback.condition, hf]
  · rw [Category.assoc, pullback.condition, hg]

/-- The infinity-category underlying the monoidal one is a point. -/
def isTerminalMonoidalUnderlying : IsTerminal (underlyingCategory (monoidal ≫ assProj)) :=
  IsTerminal.ofUniqueHom
    (fun Z => pullback.lift (pullback.lift
        (ofLabels (const (finStarVertex 1)) (fun _ => false) fun _ => Or.inr rfl)
        (const (assVertex 1)) (by rw [ofLabels_str, const_comp]; rfl))
      (stdSimplex.isTerminalObj₀.from Z) (by
        rw [pullback.lift_snd_assoc, comp_const, const_comp]; rfl))
    (fun Z m => pullback.hom_ext (monoidal_hom_ext (comp_fst_comp (monoidal ≫ assProj) _)
      (comp_fst_comp (monoidal ≫ assProj) _)) (stdSimplex.isTerminalObj₀.hom_ext _ _))

open Classical in
/-- The algebra with a given label over `⟨0⟩`. -/
def algebra (b : Bool) : assNerve.{0} ⟶ (total : SSet.{0}) :=
  ofLabels assProj (fun x => if assProj.app _ x = finStarVertex 0 then b else false) fun x => by
    by_cases h : assProj.app _ x = finStarVertex 0
    · exact Or.inl h
    · exact Or.inr (if_neg h)

/-- The algebras lie over the structure map of the associative operad. -/
theorem algebra_str (b : Bool) : algebra b ≫ str = assProj := ofLabels_str _ _ _

/-- The two algebras have different values at the object without places. -/
theorem algebra_ne : (algebra true).app _ (assVertex 0) ≠ (algebra false).app _ (assVertex 0) := by
  intro h
  have h' := congrArg label h
  rw [algebra, algebra, label_ofLabels, label_ofLabels] at h'
  exact absurd (((if_pos rfl).symm.trans h').trans (if_pos rfl)) (by decide)

/-- The two algebras have one value at the object with one place. -/
theorem algebra_one (b b' : Bool) :
    (algebra b).app _ (assVertex 1) = (algebra b').app _ (assVertex 1) := by
  have h (c : Bool) : str.app _ ((algebra c).app _ (assVertex 1)) = finStarVertex 1 :=
    congrArg (fun t => t.app _ (assVertex 1)) (algebra_str c)
  exact vertex_ext ((h b).trans (h b').symm)
    ((label_eq_false fun e => finStarVertex_one_ne ((h b).symm.trans e)).trans
      (label_eq_false fun e => finStarVertex_one_ne ((h b').symm.trans e)).symm)

/-- The bimodule operad has one object over `⟨0⟩`, which is the object without places of either
algebra. -/
theorem bmAlgColour_assVertex_zero_eq {x : bmNerve.{0} _⦋0⦌}
    (h : (bmToAss ≫ assProj).app _ x = finStarVertex 0) :
    (bmAlgColour.{0} 0).app _ (assVertex 0) = x := by
  have key : ∀ y : BM, y.n = 0 → (BM.algColour 0).obj (show Assoc from (0 : ℕ)) = y := by
    rintro ⟨_, lo, hi, _⟩ rfl
    obtain rfl : (fun _ => 0) = lo := Subsingleton.elim _ _
    obtain rfl : (fun _ => 0) = hi := Subsingleton.elim _ _
    rfl
  exact ULift.ext _ _ (ComposableArrows.ext₀ (key (x.down.obj 0)
    (congrArg (fun v : finPointedNerve.{0} _⦋0⦌ => (show ℕ from v.down.obj 0)) h)))

/-- A family of modules is determined by its algebras: a module over given algebras has no choice
at the places of the module. -/
theorem modules_hom_ext {a b : Z ⟶ relativeFunctorSpace bmToAss.{0} monoidal}
    (h : a ≫ pullback.fst _ _ ≫ (pre (coprod.desc (bmAlgColour.{0} 0) (bmAlgColour.{0} 1))).app _ =
      b ≫ pullback.fst _ _ ≫ (pre (coprod.desc (bmAlgColour.{0} 0) (bmAlgColour.{0} 1))).app _) :
    a = b := by
  have hs (k : Z ⟶ relativeFunctorSpace bmToAss monoidal) :
      uncurry (k ≫ pullback.fst _ _) ≫ monoidal = fst _ _ ≫ bmToAss := by
    rw [← uncurry_natural_right, Category.assoc, pullback.condition, ← Category.assoc,
      Published3.OverMaps.uncurry_comp_const]
  have hb (k : Z ⟶ relativeFunctorSpace bmToAss monoidal) :
      (uncurry (k ≫ pullback.fst _ _) ≫ pullback.fst _ _) ≫ str =
        fst _ _ ≫ bmToAss ≫ assProj := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.assoc]
  refine pullback.hom_ext (uncurry_injective (pullback.hom_ext
    (hom_ext ((hb a).trans (hb b).symm) ?_) ((hs a).trans (hs b).symm)))
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rintro ⟨x, z⟩ hz
  obtain rfl := bmAlgColour_assVertex_zero_eq ((congrArg (fun t =>
    t.app _ ((x, z) : (bmNerve.{0} ⊗ Z : SSet.{0}) _⦋0⦌)) (hb a)).symm.trans hz)
  have h' := congrArg uncurry h
  rw [← Category.assoc, ← Category.assoc, uncurry_pre_app, uncurry_pre_app] at h'
  have h₂ := congrArg (fun t => (coprod.inl ▷ Z) ≫ t) h'
  simp only [← Category.assoc, ← comp_whiskerRight, coprod.inl_desc] at h₂
  exact congrArg (fun t : assNerve.{0} ⊗ Z ⟶ pullback str assProj =>
    label ((t ≫ pullback.fst _ _).app _
      ((assVertex 0, z) : (assNerve.{0} ⊗ Z : SSet.{0}) _⦋0⦌))) h₂

end ComplementaryLemmas.TwoNullObjects
