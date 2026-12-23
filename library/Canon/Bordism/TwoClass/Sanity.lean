/-
Tests for the classes of collared bordisms between bordisms.
-/
import Canon.Bordism.TwoClass
import Canon.Bordism.TwoMappingCylinder
import Canon.Bordism.TwoSum
import Canon.Bordism.Witnesses.Interval
import Canon.Bordism.Witnesses.SqueezedCylinder
import Canon.Bordism.Witnesses.SwapCylinder
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.TwoChiral
import Canon.Lemmas.Bordism.TwoForget
import Canon.Lemmas.Bordism.Unoriented.TwoCollar

/-!
# Tests for `Canon.Bordism.TwoClass`

The class of a bordism between bordisms: two bordisms have the same class exactly when they are
equivalent; every class is the class of a bordism, so that a property of classes holds as soon
as it holds for the classes of bordisms; a map on bordisms which takes the same value on
equivalent bordisms factors through the classes in exactly one way, which characterises the
classes and the class map; equal classes have homeomorphic manifolds, and the class of a bordism
without points is not the class of a bordism with a point.

Examples: the identity class is the class of the cylinder, and also the class of the mapping
cylinder of the identity and of the cylinder with a squeezed collar, which is not the cylinder,
so that different bordisms can have the same class; over two copies of a closed manifold with a
point, the class of the
mapping cylinder of the exchange of the two copies is not the identity class, although the
manifolds are the same, so that over two spheres there are two classes of bordisms from the
bordism to itself.  The cylinder with a squeezed collar has the identity class, since a class
remembers the collars near the boundary only.  Between bordisms without points the collars carry
no condition, and the classes are the closed oriented manifolds up to orientation-preserving
diffeomorphism; the two orientations of the Heisenberg nilmanifold give two classes.
-/

namespace BordismB.TwoClassSanity

open scoped Manifold ContDiff
open TwoBordism

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-! ### The class map -/

/-- Two bordisms from `S` to `T` have the same class exactly when they are equivalent. -/
theorem mk_eq_mk_iff_equiv (W W' : TwoBordism S T) : Class.mk W = Class.mk W' ↔ W.Equiv W' :=
  Class.mk_eq_mk_iff

/-- Every class is the class of a bordism. -/
theorem surjective_mk : Function.Surjective (Class.mk : TwoBordism S T → Class S T) :=
  Class.exists_rep

/-- A property of classes holds for all classes as soon as it holds for the classes of
bordisms. -/
theorem forall_class_iff (P : Class S T → Prop) : (∀ a, P a) ↔ ∀ W, P (Class.mk W) :=
  ⟨fun h W => h _, fun h a => by obtain ⟨W, rfl⟩ := Class.exists_rep a; exact h W⟩

/-- The classes are the quotient of the bordisms by equivalence: a map on bordisms which takes
the same value on equivalent bordisms factors through the class map in exactly one way. -/
theorem existsUnique_lift {α : Type} (f : TwoBordism S T → α)
    (hf : ∀ W W', W.Equiv W' → f W = f W') :
    ∃! g : Class S T → α, ∀ W, g (Class.mk W) = f W := by
  refine ⟨Quotient.lift f hf, fun W => rfl, fun g hg => funext fun a => ?_⟩
  obtain ⟨W, rfl⟩ := Class.exists_rep a
  exact hg W

/-- Bordisms with the same class have homeomorphic manifolds. -/
theorem nonempty_homeomorph_of_mk_eq {W W' : TwoBordism S T} (h : Class.mk W = Class.mk W') :
    Nonempty (W.carrier ≃ₜ W'.carrier) := by
  obtain ⟨ψ, -⟩ := Class.mk_eq_mk_iff.1 h
  exact ⟨ψ.toHomeomorph⟩

/-- The class of a bordism without points is not the class of a bordism with a point. -/
theorem mk_ne_mk_of_isEmpty_of_nonempty (W W' : TwoBordism S T) [IsEmpty W.carrier]
    [Nonempty W'.carrier] : Class.mk W ≠ Class.mk W' := fun h => by
  obtain ⟨e⟩ := nonempty_homeomorph_of_mk_eq h
  obtain ⟨x⟩ := ‹Nonempty W'.carrier›
  exact isEmptyElim (e.symm x)

/-- Between bordisms without points the collars carry no condition: two bordisms have the same
class exactly when there is an orientation-preserving diffeomorphism between their manifolds.
The classes are then the closed oriented manifolds of dimension `m + 2` up to
orientation-preserving diffeomorphism. -/
theorem mk_eq_mk_iff_of_isEmpty [IsEmpty S.carrier] [IsEmpty T.carrier] (W W' : TwoBordism S T) :
    Class.mk W = Class.mk W' ↔
      ∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier,
        W.orientation.Preserves W'.orientation ψ := by
  have hM : IsEmpty M.carrier := ⟨fun x => isEmptyElim (S.inCollar (Manifold.halfLineMk 0, x))⟩
  have hN : IsEmpty N.carrier := ⟨fun y => isEmptyElim (S.outCollar (Manifold.halfLineMk 0, y))⟩
  rw [Class.mk_eq_mk_iff]
  refine ⟨fun ⟨ψ, hψ, _⟩ => ⟨ψ, hψ⟩, fun ⟨ψ, hψ⟩ => ⟨ψ, hψ, 1, one_pos,
    fun p _ => isEmptyElim p.2, fun p _ => isEmptyElim p.2, fun p _ => ?_, fun p _ => ?_⟩⟩
  · exact hM.elim (show Set.Icc (0 : ℝ) 1 × M.carrier from p.2).2
  · exact hN.elim (show Set.Icc (0 : ℝ) 1 × N.carrier from p.2).2

/-- A class remembers the orientation: there are two bordisms from the surface without points to
itself, the Heisenberg nilmanifold with its two orientations, which are diffeomorphic and have
different classes. -/
theorem exists_diffeomorph_mk_ne_mk :
    ∃ W W' : TwoBordism
        (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
        (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)),
      Nonempty (W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ W'.carrier) ∧
        Class.mk W ≠ Class.mk W' := by
  obtain ⟨W, W', e, h⟩ := exists_diffeomorph_not_equiv
  exact ⟨W, W', e, fun h' => h (Class.mk_eq_mk_iff.1 h')⟩

/-! ### Examples -/

/-- The identity class of `S` is the class of the cylinder over `S`. -/
theorem id_eq_mk_cylinder (S : BordismB M N) : Class.id S = Class.mk (TwoBordism.cylinder S) :=
  rfl

/-- The identity class of `S` is also the class of the mapping cylinder of the identity of `S`,
another bordism from `S` to `S`. -/
theorem id_eq_mk_mappingCylinder_refl (S : BordismB M N) :
    Class.id S = Class.mk (mappingCylinder (S := S) (T := S) (Diffeomorph.refl _ _ _)
      (Manifold.Orientation.Preserves.id _) ⟨1, one_pos, fun _ _ => rfl⟩
      ⟨1, one_pos, fun _ _ => rfl⟩) :=
  Class.mk_eq_mk_iff.2 ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, 1, one_pos,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The class map is not injective: over a bordism with a point, the cylinder and the cylinder
with a squeezed collar are two different bordisms with the same class. -/
theorem exists_ne_mk_eq_mk (S : BordismB M N) [Nonempty S.carrier] :
    ∃ W W' : TwoBordism S S, W ≠ W' ∧ Class.mk W = Class.mk W' :=
  ⟨squeezedCylinder S, TwoBordism.cylinder S, squeezedCylinder_ne_cylinder S,
    Class.mk_eq_mk_iff.2 (cylinder_equiv_squeezedCylinder S).symm⟩

/-- The cylinder with the squeezed collar of its source has the identity class: its collar
agrees with the collar of the cylinder near the source, and a class remembers no more. -/
theorem mk_squeezedCylinder_eq_id (S : BordismB M N) :
    Class.mk (squeezedCylinder S) = Class.id S :=
  Class.mk_eq_mk_iff.2 (cylinder_equiv_squeezedCylinder S).symm

/-- Over two copies of a closed manifold with a point, the class of the mapping cylinder of the
exchange of the two copies is not the identity class, although the two bordisms have the same
manifold: a class remembers the collars. -/
theorem mk_swapCylinder_ne_id (S : BordismB M N) [IsEmpty M.carrier] [IsEmpty N.carrier]
    [Nonempty S.carrier] : Class.mk (swapCylinder S) ≠ Class.id (S.sum S) := fun h =>
  not_equiv_cylinder_swapCylinder S (Class.mk_eq_mk_iff.1 h.symm)

/-- So over two spheres there are two classes of bordisms from the bordism to itself. -/
theorem exists_class_ne (k : ℕ) :
    ∃ a b : Class ((sphere k).sum (sphere k)) ((sphere k).sum (sphere k)), a ≠ b :=
  ⟨Class.mk (swapCylinder (sphere k)), Class.id _, mk_swapCylinder_ne_id (sphere k)⟩

/-- A class over a bordism with ends which is not the identity class.  For a bordism `S₀` and a
closed manifold `T` with a point, the cylinder over `S₀` next to the mapping cylinder of the
exchange of two copies of `T` is a bordism from `S₀ ⊔ (T ⊔ T)` to itself whose sides are those
of the cylinder over `S₀`; a segment joins the first copy of `T` in its source to the same copy
in its target in the cylinder, and not here. -/
theorem mk_cylinder_sum_swapCylinder_ne_id {E E' : ClosedOrientedManifold m} (S₀ : BordismB M N)
    (T : BordismB E E') [IsEmpty E.carrier] [IsEmpty E'.carrier] [Nonempty T.carrier] :
    Class.mk ((TwoBordism.cylinder S₀).sum (swapCylinder T)) ≠ Class.id (S₀.sum (T.sum T)) :=
  fun h => by
  obtain ⟨x⟩ := ‹Nonempty T.carrier›
  have hbot : cylinderInCollar (S₀.carrier ⊕ (T.carrier ⊕ T.carrier))
      (Manifold.halfLineMk 0, Sum.inr (Sum.inl x)) = (⊥, Sum.inr (Sum.inl x)) :=
    Prod.ext (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff _).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl
  have htop : cylinderOutCollar (S₀.carrier ⊕ (T.carrier ⊕ T.carrier))
      (Manifold.halfLineMk 0, Sum.inr (Sum.inl x)) = (⊤, Sum.inr (Sum.inl x)) :=
    Prod.ext (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff _).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl
  refine Unoriented.BordismB.TwoBordism.not_equiv_of_path_of_continuous_bool
    (W := (TwoBordism.cylinder (S₀.sum (T.sum T))).forget)
    (W' := ((TwoBordism.cylinder S₀).sum (swapCylinder T)).forget) (Sum.inr (Sum.inl x))
    (Sum.inr (Sum.inl x)) (fun u => (u, Sum.inr (Sum.inl x)))
    (Continuous.prodMk_left (Sum.inr (Sum.inl x) : S₀.carrier ⊕ (T.carrier ⊕ T.carrier)))
    hbot.symm htop.symm
    (Sum.elim (fun _ => true) fun q : Set.Icc (0 : ℝ) 1 × (T.carrier ⊕ T.carrier) =>
      q.2.isLeft)
    (continuous_const.sumElim ((continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩ :
      Continuous (Sum.isLeft : T.carrier ⊕ T.carrier → Bool)).comp continuous_snd)) ?_
    (Class.mk_eq_mk_iff.1 h.symm).forget
  exact Bool.noConfusion

/-- So over an interval next to two circles, a bordism whose ends are two points, there is a
class of bordisms from the bordism to itself which is not the identity class. -/
theorem exists_class_ne_id_interval_sum :
    ∃ a : Class (interval.sum ((sphere 0).sum (sphere 0)))
      (interval.sum ((sphere 0).sum (sphere 0))), a ≠ Class.id _ :=
  ⟨_, mk_cylinder_sum_swapCylinder_ne_id interval (sphere 0)⟩

end BordismB.TwoClassSanity
