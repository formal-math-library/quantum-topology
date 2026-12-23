import Canon.Lemmas.BandInsulator.TwistedIso

/-!
# Maps out of twisted equivariant K-groups

A function on graded twisted bundles or on triples that respects the relations gives a
homomorphism, and two homomorphisms agreeing on classes are equal.

## Main definitions

* `KTheory.ModuleClasses.liftHom`, `KTheory.KaroubiK.liftHom`: the induced homomorphisms.
-/

noncomputable section

namespace KTheory

variable {τ : EquivariantTwist} {G : Type*} [AddCommGroup G]

namespace ModuleClasses

variable {A : AlgebraTwist τ}

/-- The homomorphism induced by an additive function that vanishes on bundles with an odd
automorphism. -/
def liftHom (f : GradedTwistedBundle τ A → G)
    (hsum : ∀ P Q R : GradedTwistedBundle τ A, P.IsDirectSum Q R → f P = f Q + f R)
    (hodd : ∀ P : GradedTwistedBundle τ A, P.HasOddInvolution → f P = 0) :
    ModuleClasses τ A →+ G :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) (by
    rw [moduleRelations, AddSubgroup.closure_le]
    rintro a (⟨P, Q, R, h, rfl⟩ | ⟨P, h, rfl⟩)
    · simp [AddMonoidHom.mem_ker, hsum P Q R h]
    · simp [AddMonoidHom.mem_ker, hodd P h])

/-- The induced homomorphism on a class. -/
@[simp] lemma liftHom_mk (f : GradedTwistedBundle τ A → G) (hsum) (hodd)
    (P : GradedTwistedBundle τ A) : liftHom f hsum hodd (mk P) = f P :=
  FreeAbelianGroup.lift_apply_of f P

/-- Homomorphisms out of the group agree if they agree on classes. -/
lemma hom_ext {f g : ModuleClasses τ A →+ G} (h : ∀ P, f (mk P) = g (mk P)) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ h)

/-- A bundle with an odd automorphism has class zero. -/
lemma mk_of_hasOddInvolution {P : GradedTwistedBundle τ A} (h : P.HasOddInvolution) :
    mk P = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (Or.inr ⟨P, h, rfl⟩))

end ModuleClasses

namespace KaroubiK

/-- The homomorphism induced by an additive function of triples that vanishes on triples with
homotopic gradations. -/
def liftHom (f : GradationTriple τ → G)
    (hsum : ∀ P Q R : GradationTriple τ, P.IsDirectSum Q R → f P = f Q + f R)
    (hhom : ∀ P : GradationTriple τ, P.Homotopic → f P = 0) :
    KaroubiK τ →+ G :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) (by
    rw [karoubiRelations, AddSubgroup.closure_le]
    rintro a (⟨P, Q, R, h, rfl⟩ | ⟨P, h, rfl⟩)
    · simp [AddMonoidHom.mem_ker, hsum P Q R h]
    · simp [AddMonoidHom.mem_ker, hhom P h])

/-- The induced homomorphism on a class. -/
@[simp] lemma liftHom_mk (f : GradationTriple τ → G) (hsum) (hhom) (P : GradationTriple τ) :
    liftHom f hsum hhom (mk P) = f P :=
  FreeAbelianGroup.lift_apply_of f P

/-- Homomorphisms out of the group agree if they agree on classes. -/
lemma hom_ext {f g : KaroubiK τ →+ G} (h : ∀ P, f (mk P) = g (mk P)) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ h)

end KaroubiK

end KTheory

end
