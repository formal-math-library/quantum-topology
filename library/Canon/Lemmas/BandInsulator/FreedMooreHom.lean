import Canon.AltlandZirnbauer.Crystalline.FreedMoore
import Canon.Lemmas.BandInsulator.KHom

/-!
# Maps out of Freed and Moore's K-group

A function on graded twisted bundles that respects direct sums and vanishes on the bundles with an
odd automorphism gives a homomorphism out of Freed and Moore's K-group.  The group is a quotient of
`KTheory.ModuleClasses`, in which only an odd automorphism of square one makes a bundle zero.

## Main definitions

* `KTheory.FreedMooreK.liftHom`: the induced homomorphism.
* `KTheory.FreedMooreK.ofModuleClasses`: the quotient map.
-/

noncomputable section

namespace KTheory

variable {τ : EquivariantTwist} {P Q R : GradedTwistedBundle τ (.trivial τ)}

/-- An odd automorphism of square one is one of the bundle. -/
lemma GradedTwistedBundle.HasOddInvolution.hasOddLinearAutomorphism
    (h : P.HasOddInvolution) : P.HasOddLinearAutomorphism := by
  obtain ⟨u, hc, hc', _, h⟩ := GradedTwistedBundle.hasOddInvolution_iff_commute.1 h
  exact ⟨u, hc, hc', h⟩

/-- Isomorphic bundles have odd automorphisms together. -/
lemma GradedTwistedBundle.Iso.hasOddLinearAutomorphism (h : P.Iso Q)
    (ho : P.HasOddLinearAutomorphism) : Q.HasOddLinearAutomorphism := by
  obtain ⟨f, hf, hg⟩ := h
  obtain ⟨u, hc, hc', hu, ho⟩ := ho
  refine ⟨fun x => ((f x).symm.trans (u x)).trans (f x),
    hf.continuous.comp (hc.comp hf.continuous_symm),
    hf.continuous.comp (hc'.comp hf.continuous_symm), fun x v => ?_, fun e {x y} h v => ?_⟩
  all_goals obtain ⟨w, rfl⟩ := (f x).surjective v
  · simp [← hg, hu]
  · have h₁ := hf.map_op e h w
    have h₂ := hf.map_op e h (u x w)
    simp [← h₁, ← h₂, ho]

namespace FreedMooreK

variable {G : Type*} [AddCommGroup G]

/-- The homomorphism induced by an additive function that vanishes on bundles with an odd
automorphism. -/
def liftHom (f : GradedTwistedBundle τ (.trivial τ) → G)
    (hsum : ∀ P Q R : GradedTwistedBundle τ (.trivial τ), P.IsDirectSum Q R → f P = f Q + f R)
    (hodd : ∀ P : GradedTwistedBundle τ (.trivial τ), P.HasOddLinearAutomorphism → f P = 0) :
    FreedMooreK τ →+ G :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) (by
    rw [oddBundleRelations, AddSubgroup.closure_le]
    rintro a (⟨P, Q, R, h, rfl⟩ | ⟨P, h, rfl⟩)
    · simp [AddMonoidHom.mem_ker, hsum P Q R h]
    · simp [AddMonoidHom.mem_ker, hodd P h])

/-- The induced homomorphism on a class. -/
@[simp] lemma liftHom_mk (f : GradedTwistedBundle τ (.trivial τ) → G) (hsum) (hodd)
    (P : GradedTwistedBundle τ (.trivial τ)) : liftHom f hsum hodd (mk P) = f P :=
  FreeAbelianGroup.lift_apply_of f P

/-- Homomorphisms out of the group agree if they agree on classes. -/
lemma hom_ext {f g : FreedMooreK τ →+ G} (h : ∀ P, f (mk P) = g (mk P)) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ h)

/-- A bundle with an odd automorphism has class zero. -/
lemma mk_of_hasOddLinearAutomorphism (h : P.HasOddLinearAutomorphism) : mk P = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (Or.inr ⟨P, h, rfl⟩))

/-- A direct sum has the sum of the classes. -/
lemma mk_of_isDirectSum (h : P.IsDirectSum Q R) : mk P = mk Q + mk R := by
  have h0 : (QuotientAddGroup.mk (FreeAbelianGroup.of P - .of Q - .of R) :
      FreeAbelianGroup (GradedTwistedBundle τ (.trivial τ)) ⧸ oddBundleRelations τ) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2
      (AddSubgroup.subset_closure (Or.inl ⟨P, Q, R, h, rfl⟩))
  rw [← sub_eq_zero, ← sub_sub]
  exact h0

variable (τ) in
/-- The quotient map from the classes of graded bundles modulo those with an odd automorphism of
square one. -/
def ofModuleClasses : ModuleClasses τ →+ FreedMooreK τ :=
  ModuleClasses.liftHom mk (fun _ _ _ h => mk_of_isDirectSum h)
    fun _ h => mk_of_hasOddLinearAutomorphism h.hasOddLinearAutomorphism

/-- The quotient map on a class. -/
@[simp] lemma ofModuleClasses_mk (P : GradedTwistedBundle τ (.trivial τ)) :
    ofModuleClasses τ (.mk P) = mk P :=
  ModuleClasses.liftHom_mk _ _ _ P

/-- Isomorphic graded bundles have one class. -/
lemma mk_iso (h : P.Iso Q) : mk P = mk Q := by
  rw [← ofModuleClasses_mk, ModuleClasses.mk_iso h, ofModuleClasses_mk]

end FreedMooreK

end KTheory

end
