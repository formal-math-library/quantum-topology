/-
The weights of the factorisations into a simple object.
-/
import Canon.Lemmas.Bicategory.Semistrict.Dimension
import Canon.Lemmas.DouglasReutter.Moves.Basic

/-!
# The weights of the factorisations

For a simple object `Y` the products `dim g * dim g*` over a complete family of simple 1-morphisms
`g : C ⟶ Y`, divided by `d(C)` and summed over a complete family of simple objects `C`, give the
dimension of `Y`: only the component of `Y` contributes, and all of its members contribute
equally, as in the proof of Lemma B.6 of Douglas and Reutter.

## Main results

* `CategoryTheory.Bicategory.PlanarPivotal.rightTrace_id_dual`,
  `CategoryTheory.Bicategory.PlanarPivotal.rightTrace_id_eq_targetLoop`: the traces of the
  identities of a 1-morphism and of its dual are the two loops of their biadjoint pair.
* `DouglasReutter.Moves.homDim_self_ne_zero`: the dimension of the category of endomorphisms of a
  simple object is not zero.
* `DouglasReutter.Moves.sum_dim_mul_dim_dual`: the sum of the weights.
-/

universe w' w v u

namespace CategoryTheory.Bicategory.PlanarPivotal

variable {B : Type u} [Bicategory.{w, v} B]

/-- The counit of an adjunction along an equality of right adjoints. -/
theorem counit_ofEqRight {a b : B} {f : a ⟶ b} {g g' : b ⟶ a} (e : g = g') (adj : f ⊣ g) :
    (adj.ofEqRight e).counit = eqToHom (congrArg (· ≫ f) e.symm) ≫ adj.counit := by
  subst e
  simp [Adjunction.ofEqRight]

/-- The unit of an adjunction along an equality of right adjoints. -/
theorem unit_ofEqRight {a b : B} {f : a ⟶ b} {g g' : b ⟶ a} (e : g = g') (adj : f ⊣ g) :
    (adj.ofEqRight e).unit = adj.unit ≫ eqToHom (congrArg (f ≫ ·) e) := by
  subst e
  simp [Adjunction.ofEqRight]

variable (P : PlanarPivotal B) {a b : B} (f : a ⟶ b)

/-- The trace of the identity of a 1-morphism is the target loop of its biadjoint pair. -/
theorem rightTrace_id_eq_targetLoop :
    P.rightTrace (𝟙 f) = (P.biadjunction f).targetLoop := by
  simp [rightTrace, Biadjunction.targetLoop, PlanarPivotal.biadjunction, unit_ofEqRight]

/-- The trace of the identity of the dual is the source loop of the biadjoint pair. -/
theorem rightTrace_id_dual :
    P.rightTrace (𝟙 (P.dual f)) = (P.biadjunction f).sourceLoop := by
  simp [rightTrace, Biadjunction.sourceLoop, PlanarPivotal.biadjunction, counit_ofEqRight,
    P.adj_unit_congr (P.dual_dual f)]

end CategoryTheory.Bicategory.PlanarPivotal

namespace DouglasReutter.Moves

open CategoryTheory Bicategory SemistrictMonoidal

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal}
  (S : Pivotal P)

include h P in
/-- In characteristic zero the dimension of the category of endomorphisms of a simple object is
not zero. -/
theorem homDim_self_ne_zero [CharZero k] {A : B} (hA : IsSimple A) : homDim k A A ≠ 0 := by
  have := h.locallyLinear
  have := h.isFinitePresemisimple
  have := (IsFinitePresemisimple.isFiniteSemisimple (k := k) A A).finite_simpleClasses
  have := Fintype.ofFinite (IsFinitePresemisimple.SimpleHom A A)
  have := h.isPresemisimple.simple_id_of_isSimple hA
  have : Nonempty (IsFinitePresemisimple.SimpleHom A A) :=
    let ⟨x, _⟩ := IsFinitePresemisimple.exists_iso_out (𝟙 A)
    ⟨x⟩
  have key := SquaredNorm.sum_inv_sum_ne_zero_of_nonneg_roots
    (fun (_ : Unit) (x : IsFinitePresemisimple.SimpleHom A A) =>
      endScalar k (P.biadjunction x.1.out).sourceLoop *
        endScalar k (P.biadjunction x.1.out).targetLoop)
    (fun _ x => by
      have := x.2
      have := IsFinitePresemisimple.simple_of_biadjunction (k := k) (P.biadjunction x.1.out)
      exact mul_ne_zero (IsFinitePresemisimple.endScalar_sourceLoop_ne_zero hA _)
        (IsFinitePresemisimple.endScalar_sourceLoop_ne_zero hA (P.biadjunction x.1.out).symm))
    fun _ x => IsFinitePresemisimple.exists_monic_aeval_loops P.toPlanarPivotal hA x
  rw [IsFinitePresemisimple.homDim_eq_sum_loops fun x => P.biadjunction x.1.out]
  intro h0
  simp [h0] at key

/-- The product of the dimensions of a simple 1-morphism and of its dual is the product of the
dimensions of their targets and the squared norm. -/
theorem dim_mul_dim_dual {C Y : B} (hC : IsSimple C) (hY : IsSimple Y) (g : C ⟶ Y) [Simple g] :
    h.dim S g * h.dim S (P.dual g) = h.objDim S Y * h.objDim S C * squaredNorm k g := by
  have := h.locallyLinear
  have := h.isFinitePresemisimple
  rw [IsFinitePresemisimple.squaredNorm_eq_loops (P.biadjunction g)]
  have key : ∀ {A X : B} (f : A ⟶ X) (hX : IsSimple X),
      h.dim S f = endScalar k (P.rightTrace (𝟙 f)) * h.objDim S X := fun {A X} f hX => by
    change h.endUnitEquiv (S.backTrace (𝟙 f)) = _
    rw [← S.backTrace_rightTrace,
      ← IsFinitePresemisimple.endScalar_smul_eq (k := k) hX (P.rightTrace (𝟙 f)),
      h.backTrace_smul, map_smul, IsFinitePresemisimple.endScalar_smul_eq (k := k) hX]
    rfl
  rw [key g hY, key (P.dual g) hC, P.toPlanarPivotal.rightTrace_id_dual,
    P.toPlanarPivotal.rightTrace_id_eq_targetLoop]
  ring

/-- **The weights sum to the dimension**: over complete families of simple objects `C` and of
simple 1-morphisms `g : C ⟶ Y` into a simple object `Y` the sum of `dim g * dim g* / d(C)` is
`dim Y`. -/
theorem sum_dim_mul_dim_dual [CharZero k] (O : ObjectFamily B) {Y : B} (hY : IsSimple Y)
    (G : ∀ i, HomFamily (O.obj i) Y) :
    ∑ i, (h.simpleDim S ⟨O.obj i, O.isSimple i⟩)⁻¹ *
        ∑ l, h.dim S ((G i).hom l) * h.dim S (P.dual ((G i).hom l)) = h.objDim S Y := by
  classical
  have := h.locallyLinear
  have := h.isFinitePresemisimple
  have := h.isPresemisimple.isLocallySemisimple
  let s : Fin O.card → {X : B // IsSimple X} := fun i => ⟨O.obj i, O.isSimple i⟩
  let c : {X : B // IsSimple X} → SimpleComponents B := Quot.mk SameComponent
  let m : SimpleComponents B := c ⟨Y, hY⟩
  have hn : ∀ i, numSimpleClassesInComponent (s i) =
      (Finset.univ.filter fun j => c (s j) = c (s i)).card := fun i =>
    numSimpleClassesInComponent_eq_card s O.eq_of_equivalence
      (fun X => O.exists_equivalence X.1 X.2) simpleComponents_mk_eq_of_equivalence (s i)
  have hterm : ∀ i, (h.simpleDim S (s i))⁻¹ *
      ∑ l, h.dim S ((G i).hom l) * h.dim S (P.dual ((G i).hom l)) =
        if c (s i) = m then
          h.objDim S Y * ((Finset.univ.filter fun j => c (s j) = m).card : k)⁻¹ else 0 :=
      fun i => by
    split_ifs with hi
    · have hdim : homDim k (O.obj i) Y = ∑ l, squaredNorm k ((G i).hom l) :=
        homDim_eq_sum k (fun p _ _ t η => LocallyLinear.whiskerLeft_smul p t η)
          (fun t η r => LocallyLinear.smul_whiskerRight t η r) (G i).hom (G i).simple
          (G i).eq_of_iso (G i).exists_iso
          (fun l φ => have := (G i).simple l; h.exists_eq_smul_id _ φ)
      have hsame : SameComponent (s i) ⟨Y, hY⟩ :=
        (simpleComponents_mk_eq_iff h.isPresemisimple).1 hi
      rw [Finset.sum_congr rfl fun l _ =>
        have := (G i).simple l
        dim_mul_dim_dual h S (O.isSimple i) hY ((G i).hom l)]
      rw [← Finset.mul_sum, ← hdim,
        IsFinitePresemisimple.homDim_eq_of_sameComponent
          (SameComponent.refl (s i)) hsame, IsPrefusion.simpleDim, hn, hi]
      have hpos : ((Finset.univ.filter fun j => c (s j) = m).card : k) ≠ 0 :=
        Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨i, by simp [hi]⟩)
      have h1 := h.objDim_ne_zero S (O.isSimple i)
      have h2 : homDim k (O.obj i) (O.obj i) ≠ 0 :=
        homDim_self_ne_zero h (P := P) (O.isSimple i)
      simp only [s]
      field_simp
    · have : IsEmpty (Fin (G i).card) := ⟨fun l => hi (Quot.sound ⟨(G i).hom l, fun hz =>
        have := (G i).simple l
        id_nonzero ((G i).hom l) (hz.eq_of_src _ _)⟩)⟩
      simp
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  obtain ⟨i₀, hi₀⟩ := O.exists_equivalence Y hY
  have hpos : ((Finset.univ.filter fun j => c (s j) = m).card : k) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨i₀, by
      simpa using (simpleComponents_mk_eq_of_equivalence (Y := s i₀) (X := ⟨Y, hY⟩) hi₀).symm⟩)
  field_simp

end DouglasReutter.Moves
