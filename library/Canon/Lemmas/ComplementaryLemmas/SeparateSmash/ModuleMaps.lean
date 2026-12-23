import Canon.Lemmas.ComplementaryLemmas.SeparateSmash.Cantor

/-!
# Points of modules over a discrete monoid

In the model of separate continuity a left module over a discrete monoid with zero is a based space
with an action, its maps are the equivariant based continuous functions, and maps out of `E ∧_A M`
are determined by their values at the classes of the pairs `(a, x)`.
-/

open CategoryTheory CategoryTheory.Limits CoordinateFree Opposite Topology

noncomputable section

namespace ComplementaryLemmas.SeparateSmash

open SpectrumEquivalence LSmashStructure.SAlgebra

/-- Equal maps have equal values. -/
theorem congr_fn {M N : Space} {f g : M ⟶ N} (h : f = g) (x : car M) : fn f x = fn g x := by rw [h]

variable {A : Type} [MonoidWithZero A] [TopologicalSpace A] [DiscreteTopology A]

/-- The points of a left module. -/
abbrev Pt (M : (alg A).Mod) : Type := car M.obj.carrier

/-- The action of the monoid on the points of a left module. -/
def actFn (M : (alg A).Mod) (a : A) (x : Pt M) : Pt M := fn M.obj.act (sm (M := monObj A) a x)

/-- Each element of the monoid acts continuously. -/
theorem continuous_actFn (M : (alg A).Mod) (a : A) : Continuous (actFn M a) :=
  (continuous_fn M.obj.act).comp (continuous_sm_right (M := monObj A) a)

/-- The action is associative. -/
theorem actFn_mul (M : (alg A).Mod) (a b : A) (x : Pt M) :
    actFn M (a * b) x = actFn M a (actFn M b x) :=
  congr_fn M.obj.act_assoc
    (sm (M := smObj (monObj A) (monObj A)) (sm (M := monObj A) (N := monObj A) a b) x)

/-- The unit acts as the identity. -/
theorem actFn_one (M : (alg A).Mod) (x : Pt M) : actFn M 1 x = x :=
  congr_fn M.obj.act_unit (sm (M := sphere) true x)

/-- The zero acts as the base point. -/
theorem actFn_zero (M : (alg A).Mod) (x : Pt M) : actFn M 0 x = pt M.obj.carrier :=
  (congrArg (fn M.obj.act) (sm_pt_left (M := monObj A) x)).trans (fn_base M.obj.act)

/-- The monoid keeps the base point. -/
theorem actFn_pt (M : (alg A).Mod) (a : A) : actFn M a (pt M.obj.carrier) = pt M.obj.carrier :=
  (congrArg (fn M.obj.act) (sm_pt_right (M := monObj A) a)).trans (fn_base M.obj.act)

/-- Maps of left modules are equivariant. -/
theorem fn_actFn {M N : (alg A).Mod} (f : M ⟶ N) (a : A) (x : Pt M) :
    fn f.hom.hom (actFn M a x) = actFn N a (fn f.hom.hom x) :=
  (congr_fn f.hom.comm (sm (M := monObj A) a x)).symm

/-- The map of left modules of an equivariant based continuous function. -/
def modHom {M N : (alg A).Mod} (φ : Pt M → Pt N) (hc : Continuous φ)
    (hφ : φ (pt M.obj.carrier) = pt N.obj.carrier)
    (h : ∀ a x, φ (actFn M a x) = actFn N a (φ x)) : M ⟶ N :=
  ObjectProperty.homMk ⟨homMk φ hc hφ, hom_ext_sm (M := monObj A) fun a x => (h a x).symm⟩

/-- Maps of left modules agree once their functions agree. -/
theorem mod_hom_ext {M N : (alg A).Mod} {f g : M ⟶ N}
    (h : ∀ x, fn f.hom.hom x = fn g.hom.hom x) : f = g :=
  ObjectProperty.hom_ext _ (LSmashStructure.ModuleSpectrum.Hom.ext (hom_ext h))

/-- Maps out of `E ∧_A M` agree once they agree on the classes of all `(a, x)`. -/
theorem relSmash_ext {E : (alg A).RightMod} {M : (alg A).Mod} {Z : Space} {f g : relSmash E M ⟶ Z}
    (h : ∀ (a : car E.carrier) (x : Pt M),
      fn f (fn (relSmashπ E M) (sm a x)) = fn g (fn (relSmashπ E M) (sm a x))) : f = g :=
  relSmash_hom_ext (hom_ext_sm h)

/-- A map of left modules that becomes invertible in the derived category is bijective on path
components. -/
theorem bijective_pi0_of_isIso {M N : (alg A).Mod} (f : M ⟶ N)
    [IsIso ((Mod.weakEquivalences (alg A)).Q.map f)] : Function.Bijective
      (DeltaGeneratedQuillen.pi0Map ⟨fn f.hom.hom, continuous_fn f.hom.hom⟩) :=
  (isIso_iff_bijective ((Cantor.pi0 A).map f)).1 <|
    (NatIso.isIso_map_iff (Localization.fac (Cantor.pi0 A) (Cantor.pi0_isInvertedBy A)
      (Mod.weakEquivalences (alg A)).Q) f).1 <|
        inferInstanceAs (IsIso ((Localization.lift (Cantor.pi0 A) _ _).map
          ((Mod.weakEquivalences (alg A)).Q.map f)))

end ComplementaryLemmas.SeparateSmash
