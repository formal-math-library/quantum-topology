import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Abel

/-!
# The completion of a group algebra and the Malcev Lie algebra

For a group `G` and a commutative ring `k`, the completion `k[G]^ = lim_m k[G] / J^m` of the group
algebra at the powers of its augmentation ideal `J` is a complete Hopf algebra: its completed
tensor square is the completion of `k[G × G]`, and the comultiplication is induced by the
diagonal of `G`.  Over a field of characteristic zero its primitive elements form the Malcev Lie
algebra of `G`.

## Main definitions

* `Group.GroupAlgebraCompletion k G`: the completion, an algebra of compatible sequences.
* `Group.GroupAlgebraCompletion.of k G`: the canonical map from `k[G]`.
* `Group.GroupAlgebraCompletion.filtration k G m`: the completed `m`-th power of the augmentation
  ideal.
* `Group.GroupAlgebraCompletion.map k f`: the map induced by a homomorphism of groups.
* `Group.GroupAlgebraCompletion.comul k G`: the completed comultiplication.
* `Group.GroupAlgebraCompletion.malcevLie k G`: the Lie algebra of primitive elements.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Group

variable (k : Type*) [CommRing k] (G : Type*) [Group G]

namespace GroupAlgebraCompletion

/-- The augmentation ideal of the group algebra. -/
abbrev augIdeal : Ideal (MonoidAlgebra k G) :=
  RingHom.ker (MonoidAlgebra.lift k k G (1 : G →* k))

/-- The quotient `k[G] / J^m`. -/
abbrev Level (m : ℕ) : Type _ :=
  MonoidAlgebra k G ⧸ augIdeal k G ^ m

/-- The projection `k[G] / J^(m+1) → k[G] / J^m`. -/
def transition (m : ℕ) : Level k G (m + 1) →ₐ[k] Level k G m :=
  Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right m.le_succ)

/-- The sequences compatible with the projections. -/
def compatible : Subalgebra k (∀ m, Level k G m) where
  carrier := {x | ∀ m, transition k G m (x (m + 1)) = x m}
  mul_mem' {x y} hx hy m := by simp only [Pi.mul_apply, map_mul, hx m, hy m]
  add_mem' {x y} hx hy m := by simp only [Pi.add_apply, map_add, hx m, hy m]
  algebraMap_mem' r m := by simp only [Pi.algebraMap_apply, AlgHom.commutes]

end GroupAlgebraCompletion

/-- The completion `k[G]^ = lim_m k[G] / J^m` of the group algebra of `G` at the powers of its
augmentation ideal `J`: the sequences of classes compatible with the projections, an algebra
under the termwise operations.

See more: standard textbooks
Convention: `k` is any commutative ring and `G` any group; the term of index `0` is the zero ring. -/
def GroupAlgebraCompletion : Type _ :=
  GroupAlgebraCompletion.compatible k G

namespace GroupAlgebraCompletion

instance instRing : Ring (GroupAlgebraCompletion k G) :=
  inferInstanceAs (Ring (compatible k G))

instance instAlgebra : Algebra k (GroupAlgebraCompletion k G) :=
  inferInstanceAs (Algebra k (compatible k G))

/-- The class modulo `J^m`. -/
def proj (m : ℕ) : GroupAlgebraCompletion k G →ₐ[k] Level k G m :=
  (Pi.evalAlgHom k (Level k G) m).comp (compatible k G).val

/-- Two elements with the same classes modulo every power are equal. -/
theorem ext {x y : GroupAlgebraCompletion k G} (h : ∀ m, proj k G m x = proj k G m y) : x = y :=
  Subtype.ext (funext h)

/-- The canonical map from the group algebra to its completion.

See more: standard textbooks -/
def of : MonoidAlgebra k G →ₐ[k] GroupAlgebraCompletion k G :=
  (AlgHom.pi (R := k) fun m => Ideal.Quotient.mkₐ k (augIdeal k G ^ m)).codRestrict
    (compatible k G) fun _ _ => rfl

/-- The completed `m`-th power of the augmentation ideal: the elements whose class modulo `J^m`
vanishes. These submodules filter the completion, the `0`-th being everything.

See more: standard textbooks -/
def filtration (m : ℕ) : Submodule k (GroupAlgebraCompletion k G) :=
  LinearMap.ker (proj k G m).toLinearMap

variable {G} {H : Type*} [Group H]

/-- The map of group algebras carries the powers of the augmentation ideals into each other. -/
theorem mapDomain_mem_pow (f : G →* H) (m : ℕ) {a : MonoidAlgebra k G}
    (ha : a ∈ augIdeal k G ^ m) :
    MonoidAlgebra.mapDomainAlgHom k k f a ∈ augIdeal k H ^ m := by
  induction m generalizing a with
  | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ m ih =>
    rw [Submodule.pow_succ] at ha ⊢
    refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · rw [map_mul]
      refine Ideal.mul_mem_mul (ih hx) ?_
      rw [RingHom.mem_ker] at hy ⊢
      have e : (MonoidAlgebra.lift k k H (1 : H →* k)).comp
          (MonoidAlgebra.mapDomainAlgHom k k f) = MonoidAlgebra.lift k k G 1 :=
        MonoidAlgebra.algHom_ext (fun g => by simp) (Subsingleton.elim _ _)
      rw [← AlgHom.comp_apply, e]
      exact hy
    · rw [map_add]; exact Ideal.add_mem _ hx hy

/-- The map of quotients induced by a homomorphism of groups. -/
def levelMap (f : G →* H) (m : ℕ) : Level k G m →ₐ[k] Level k H m :=
  Ideal.Quotient.liftₐ (augIdeal k G ^ m)
    ((Ideal.Quotient.mkₐ k (augIdeal k H ^ m)).comp (MonoidAlgebra.mapDomainAlgHom k k f))
    fun a ha => by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact mapDomain_mem_pow k f m ha

/-- The map of completions induced by a homomorphism of groups.

See more: standard textbooks -/
def map (f : G →* H) : GroupAlgebraCompletion k G →ₐ[k] GroupAlgebraCompletion k H :=
  (AlgHom.pi (R := k) fun m => (levelMap k f m).comp (proj k G m)).codRestrict
    (compatible k H) fun x m => by
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj k G (m + 1) x)
      have hm : proj k G m x = transition k G m (proj k G (m + 1) x) := (x.2 m).symm
      change transition k H m (levelMap k f (m + 1) (proj k G (m + 1) x)) =
        levelMap k f m (proj k G m x)
      rw [hm, ← ha]
      rfl

variable (G)

/-- The completed comultiplication of `k[G]^`, with values in the completed tensor square
`k[G × G]^` of the completion: the map induced by the diagonal `g ↦ (g, g)`.

See more: standard textbooks
Convention: `k[G]^ ⊗̂ k[G]^` is taken as `k[G × G]^`, with `x ⊗ y` the product of the images of `x` and `y` under the two inclusions of the factors. -/
def comul : GroupAlgebraCompletion k G →ₐ[k] GroupAlgebraCompletion k (G × G) :=
  map k ((MonoidHom.id G).prod (MonoidHom.id G))

/-- The inclusion `x ↦ x ⊗ 1` into the completed tensor square.

See more: standard textbooks -/
def includeLeft : GroupAlgebraCompletion k G →ₐ[k] GroupAlgebraCompletion k (G × G) :=
  map k (MonoidHom.inl G G)

/-- The inclusion `x ↦ 1 ⊗ x` into the completed tensor square.

See more: standard textbooks -/
def includeRight : GroupAlgebraCompletion k G →ₐ[k] GroupAlgebraCompletion k (G × G) :=
  map k (MonoidHom.inr G G)

/-- The images of the two inclusions commute. -/
theorem include_comm (x y : GroupAlgebraCompletion k G) :
    includeLeft k G x * includeRight k G y = includeRight k G y * includeLeft k G x := by
  refine ext k _ fun m => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj k G m x)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (proj k G m y)
  rw [map_mul, map_mul]
  change levelMap k _ m (proj k G m x) * levelMap k _ m (proj k G m y) =
    levelMap k _ m (proj k G m y) * levelMap k _ m (proj k G m x)
  rw [← ha, ← hb]
  change Ideal.Quotient.mk _ _ * Ideal.Quotient.mk _ _ =
    Ideal.Quotient.mk _ _ * Ideal.Quotient.mk _ _
  rw [← map_mul, ← map_mul]
  refine congrArg _ ?_
  clear ha hb
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' h h' => simp only [map_add, add_mul, mul_add, h, h']
  | single g r =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b b' h h' => simp only [map_add, add_mul, mul_add, h, h']
    | single g' r' => simp [MonoidAlgebra.single_mul_single, mul_comm r r']

/-- The Malcev Lie algebra `m(G)`: the primitive elements `Δ x = x ⊗ 1 + 1 ⊗ x` of the completed
group algebra, with the commutator as bracket. For a field of characteristic zero this is the
usual Malcev Lie algebra of `G`.

See more: standard textbooks -/
def malcevLie : LieSubalgebra k (GroupAlgebraCompletion k G) where
  carrier := {x | comul k G x = includeLeft k G x + includeRight k G x}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    rw [hx, hy]
    abel
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, map_smul] at *
    rw [hx, smul_add]
  lie_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, LieRing.of_associative_ring_bracket, map_sub, map_mul] at *
    rw [hx, hy]
    simp only [add_mul, mul_add, include_comm k G x y, include_comm k G y x]
    abel

end GroupAlgebraCompletion

end Group
