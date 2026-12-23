import Canon.HigherFusion.FusionTwo.GradedTwoVect
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Graded 2-vector spaces by matrices of vector spaces

A 1-morphism of graded 2-vector spaces in coordinates has a matrix of finite-dimensional vector
spaces: the entry at two summands is free on the basis vectors between them.  The 2-morphisms are
the matrices of linear maps, the matrices that occur are those with zero entries between summands
of different degrees, and the dimensions of a composite are the product of matrices.

## Main results

* `ComplementaryLemmas.GradedTwoVect.matrixFunctor X Y`: the matrix of a 1-morphism, with its instances
  `Full` and `Faithful`;
* `ComplementaryLemmas.GradedTwoVect.exists_iso_matrix_iff`: the matrices that occur;
* `ComplementaryLemmas.GradedTwoVect.card_entry_comp`: composition multiplies matrices.
-/

universe u v

open CategoryTheory HigherFusion HigherFusion.GradedTwoVect
open scoped Classical

noncomputable section

namespace ComplementaryLemmas.GradedTwoVect

variable {k : Type u} {G : Type v} {X Y Z : HigherFusion.GradedTwoVect k G}

/-- The basis vectors of a 1-morphism between two given summands. -/
abbrev Entry (f : X ⟶ Y) (x : X.ι) (y : Y.ι) : Type :=
  {b : f.basis // f.src b = x ∧ f.tgt b = y}

/-- The basis vectors of a composite between two summands are the pairs of basis vectors through
some summand in the middle. -/
def entryComp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.ι) (z : Z.ι) :
    Entry (f ≫ g) x z ≃ Σ y, Entry f x y × Entry g y z where
  toFun p := ⟨f.tgt p.1.fst, ⟨p.1.fst, p.2.1, rfl⟩, ⟨p.1.snd, p.1.meet.symm, p.2.2⟩⟩
  invFun q := ⟨Meet.mk q.2.1.1 q.2.2.1 (q.2.1.2.2.trans q.2.2.2.1.symm), q.2.1.2.1, q.2.2.2.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨y, ⟨b, hb, rfl⟩, c⟩
    rfl

/-- **Composition multiplies matrices**: the number of basis vectors of a composite between two
summands is the entry of the product of the matrices of numbers of basis vectors. -/
theorem card_entry_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.ι) (z : Z.ι) :
    Fintype.card (Entry (f ≫ g) x z) =
      ∑ y, Fintype.card (Entry f x y) * Fintype.card (Entry g y z) := by
  rw [Fintype.card_congr (entryComp f g x z), Fintype.card_sigma]
  exact Finset.sum_congr rfl fun y _ => Fintype.card_prod _ _

/-- The identity has the identity matrix. -/
theorem card_entry_id (x y : X.ι) : Fintype.card (Entry (𝟙 X) x y) = if x = y then 1 else 0 := by
  split_ifs with h
  · exact Fintype.card_eq_one_iff.2 ⟨⟨x, rfl, h⟩, fun b => Subtype.ext b.2.1⟩
  · exact Fintype.card_eq_zero_iff.2 ⟨fun b => h (b.2.1.symm.trans b.2.2)⟩

variable [Field k]

/-- The value of a 2-morphism on vectors, entry by entry. -/
def entryMap {f g : X ⟶ Y} (η : f ⟶ g) (x : X.ι) (y : Y.ι) :
    (Entry f x y → k) →ₗ[k] (Entry g x y → k) where
  toFun v c := ∑ b, η.mat b.1 c.1 * v b
  map_add' v w := funext fun c => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r v := funext fun c => by simp [Finset.mul_sum, mul_left_comm]

theorem entryMap_id (f : X ⟶ Y) (x : X.ι) (y : Y.ι) :
    entryMap (𝟙 f : f ⟶ f) x y = LinearMap.id := by
  refine LinearMap.ext fun v => funext fun c => ?_
  change ∑ b : Entry f x y, (𝟙 f : f ⟶ f).mat b.1 c.1 * v b = v c
  simp [id_mat, Subtype.coe_inj]

theorem entryMap_comp {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h) (x : X.ι) (y : Y.ι) :
    entryMap (η ≫ θ) x y = entryMap θ x y ∘ₗ entryMap η x y := by
  refine LinearMap.ext fun v => funext fun c => ?_
  change ∑ b : Entry f x y, (η ≫ θ).mat b.1 c.1 * v b =
    ∑ d : Entry g x y, θ.mat d.1 c.1 * ∑ b : Entry f x y, η.mat b.1 d.1 * v b
  simp only [comp_mat, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hs : ∀ d ∈ Finset.univ, ∑ b : Entry f x y, η.mat b.1 d * θ.mat d c.1 * v b ≠ 0 →
      g.src d = x ∧ g.tgt d = y := fun d _ hd => by
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    have := θ.ends (right_ne_zero_of_mul (left_ne_zero_of_mul hb))
    exact ⟨this.1.trans c.2.1, this.2.trans c.2.2⟩
  rw [← Finset.sum_filter_of_ne hs,
    Finset.sum_subtype (p := fun d => g.src d = x ∧ g.tgt d = y) _ (by simp)]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by ring

/-- The matrix of finite-dimensional vector spaces of a 1-morphism, and the matrix of linear maps of
a 2-morphism. -/
def matrixFunctor (X Y : HigherFusion.GradedTwoVect k G) :
    (X ⟶ Y) ⥤ (X.ι → Y.ι → FGModuleCat.{u} k) where
  obj f := fun x y => FGModuleCat.of k (Entry f x y → k)
  map η := fun x y => FGModuleCat.ofHom (entryMap η x y)
  map_id f := funext fun x => funext fun y => FGModuleCat.hom_ext (entryMap_id f x y)
  map_comp η θ := funext fun x => funext fun y => FGModuleCat.hom_ext (entryMap_comp η θ x y)

instance faithful_matrixFunctor : (matrixFunctor X Y).Faithful where
  map_injective {f g} η θ h := by
    refine hom₂_ext fun b c => ?_
    by_cases hbc : SameEnds f g b c
    · have e := congrFun (congrFun h (f.src b)) (f.tgt b)
      have e' : entryMap η (f.src b) (f.tgt b) = entryMap θ (f.src b) (f.tgt b) :=
        congrArg (fun t => t.hom.hom) e
      have e'' := congrFun (LinearMap.congr_fun e' (Pi.single ⟨b, rfl, rfl⟩ 1))
        ⟨c, hbc.1.symm, hbc.2.symm⟩
      simpa [entryMap, Pi.single_apply] using e''
    · rw [η.mat_eq_zero b c hbc, θ.mat_eq_zero b c hbc]

instance full_matrixFunctor : (matrixFunctor X Y).Full where
  map_surjective {f g} φ := by
    let m : f.basis → g.basis → k := fun b c => if h : SameEnds f g b c then
      (φ (f.src b) (f.tgt b)).hom.hom (Pi.single ⟨b, rfl, rfl⟩ 1 : Entry f _ _ → k)
        ⟨c, h.1.symm, h.2.symm⟩ else 0
    refine ⟨⟨m, fun b c h => dif_neg h⟩, funext fun x => funext fun y =>
      FGModuleCat.hom_ext (LinearMap.pi_ext' fun b => LinearMap.ext_ring (funext fun c => ?_))⟩
    obtain ⟨b, rfl, rfl⟩ := b
    change ∑ b' : Entry f _ _, m b'.1 c.1 * (Pi.single ⟨b, rfl, rfl⟩ 1 : Entry f _ _ → k) b' = _
    exact Eq.trans (b := m b c.1) (by simp [Pi.single_apply]) (dif_pos ⟨c.2.1.symm, c.2.2.symm⟩)

/-- The dimension of an entry is the number of its basis vectors. -/
theorem finrank_matrixFunctor (f : X ⟶ Y) (x : X.ι) (y : Y.ι) :
    Module.finrank k ((matrixFunctor X Y).obj f x y) = Fintype.card (Entry f x y) :=
  Module.finrank_fintype_fun_eq_card k

/-- Vector spaces of one finite dimension are isomorphic. -/
def isoOfFinrankEq (V W : FGModuleCat.{u} k) (h : Module.finrank k V = Module.finrank k W) :
    V ≅ W :=
  LinearEquiv.toFGModuleCatIso (LinearEquiv.ofFinrankEq V W h)

/-- **The matrices that occur** are those with zero entries between summands of different
degrees. -/
theorem exists_iso_matrix_iff (M : X.ι → Y.ι → FGModuleCat.{u} k) :
    (∃ f, Nonempty ((matrixFunctor X Y).obj f ≅ M)) ↔
      ∀ x y, Module.finrank k (M x y) ≠ 0 → Y.deg y = X.deg x := by
  constructor
  · rintro ⟨f, ⟨e⟩⟩ x y h
    rw [← (FGModuleCat.isoToLinearEquiv (Pi.isoApp (Pi.isoApp e x) y)).finrank_eq,
      finrank_matrixFunctor] at h
    obtain ⟨b, rfl, rfl⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero h)
    exact f.deg_tgt b
  · intro h
    let f : X ⟶ Y := ⟨Σ x, Σ y, Fin (Module.finrank k (M x y)), fun b => b.1, fun b => b.2.1,
      fun b => h b.1 b.2.1 (Nat.pos_iff_ne_zero.1 b.2.2.pos)⟩
    refine ⟨f, ⟨Pi.isoMk fun x => Pi.isoMk fun y =>
      isoOfFinrankEq _ _ ((finrank_matrixFunctor f x y).trans ?_)⟩⟩
    let e (i : Fin (Module.finrank k (M x y))) : Entry f x y := ⟨⟨x, y, i⟩, rfl, rfl⟩
    have he : Function.Bijective e := by
      refine ⟨fun i j h => ?_, ?_⟩
      · exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (Subtype.mk.inj h)).2)).2
      · rintro ⟨⟨x, y, i⟩, rfl, rfl⟩
        exact ⟨i, rfl⟩
    exact (Fintype.card_of_bijective he).symm.trans (Fintype.card_fin _)

end ComplementaryLemmas.GradedTwoVect

end
