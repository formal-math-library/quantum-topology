import Canon.Lemmas.ComplementaryLemmas.SeparateSmash.ModuleMaps

/-!
# A central idempotent of a discrete monoid

Let `A` be a discrete monoid with zero and `e` a central idempotent. The right module `Ae` over the
S-algebra `A` splits off the part of a left module on which `e` is the identity: `Ae ∧_A M ≅ eM`.
-/

open CategoryTheory CategoryTheory.Limits CoordinateFree Opposite Topology

noncomputable section

namespace ComplementaryLemmas.SeparateSmash

open LSmashStructure.SAlgebra (relSmash relSmashπ relSmashMap)
open SpectrumEquivalence

variable {A : Type} [MonoidWithZero A] [TopologicalSpace A] [DiscreteTopology A]

/-- The points of a left module on which `e` is the identity. -/
abbrev FixedPt (e : A) (M : (alg A).Mod) : Type := {x : Pt M // actFn M e x = x}

variable {e : A} (he : e * e = e) (hc : ∀ a, a * e = e * a)

include hc in
/-- A central element keeps what the monoid makes of its fixed points. -/
theorem actFn_fixed (M : (alg A).Mod) (a : A) (x : FixedPt e M) :
    actFn M e (actFn M a x.1) = actFn M a x.1 := by
  rw [← actFn_mul, ← hc, actFn_mul, x.2]

/-- The part `eM` of a left module on which the central idempotent `e` is the identity. -/
def fixedMod (M : (alg A).Mod) : (alg A).Mod :=
  lmod (X := FixedPt e M) (x₀ := ⟨pt M.obj.carrier, actFn_pt M e⟩)
    (fun a x => ⟨actFn M a x.1, actFn_fixed hc M a x⟩)
    (fun a => ((continuous_actFn M a).comp continuous_subtype_val).subtype_mk _)
    (fun x => Subtype.ext (actFn_zero M x.1)) (fun x => Subtype.ext (actFn_one M x.1))
    (fun a => Subtype.ext (actFn_pt M a)) fun a b x => Subtype.ext (actFn_mul M a b x.1)

/-- The functor `M ↦ eM`. -/
def fixedFunctor : (alg A).Mod ⥤ (alg A).Mod where
  obj := fixedMod hc
  map {M N} f := modHom (M := fixedMod hc M) (N := fixedMod hc N)
    (fun x : FixedPt e M =>
      (⟨fn f.hom.hom x.1, (fn_actFn f e x.1).symm.trans (congrArg _ x.2)⟩ : FixedPt e N))
    (((continuous_fn f.hom.hom).comp continuous_subtype_val).subtype_mk _)
    (Subtype.ext (fn_base f.hom.hom)) fun a x => Subtype.ext (fn_actFn f a x.1)
  map_id _ := mod_hom_ext fun _ => rfl
  map_comp _ _ := mod_hom_ext fun _ => rfl

/-- The maps `M → eM`, `x ↦ ex`. -/
def toFixed : 𝟭 (alg A).Mod ⟶ fixedFunctor hc where
  app M := modHom (M := M) (N := fixedMod hc M)
    (fun x : Pt M => (⟨actFn M e x, (actFn_mul M e e x).symm.trans
      (congrArg (fun a => actFn M a x) he)⟩ : FixedPt e M))
    ((continuous_actFn M e).subtype_mk _) (Subtype.ext (actFn_pt M e)) fun a x =>
      Subtype.ext ((actFn_mul M e a x).symm.trans
        ((congrArg (fun a => actFn M a x) (hc a).symm).trans (actFn_mul M a e x)))
  naturality _ _ f := mod_hom_ext fun x => Subtype.ext (fn_actFn f e x).symm

/-- The points of the right module `Ae`. -/
abbrev IdemPt (e : A) : Type := {a : A // a * e = a}

/-- The right module `Ae`. -/
def idemRight : (alg A).RightMod :=
  rmod (X := IdemPt e) (x₀ := ⟨0, zero_mul e⟩)
    (fun x a => ⟨x.1 * a, by rw [mul_assoc, hc, ← mul_assoc, x.2]⟩)
    (fun _ => continuous_of_discreteTopology) (fun x => Subtype.ext (mul_zero x.1))
    (fun x => Subtype.ext (mul_one x.1)) (fun a => Subtype.ext (zero_mul a))
    fun x a b => Subtype.ext (mul_assoc x.1 a b)

include hc in
/-- The elements of `Ae` have values on which `e` is the identity. -/
theorem actFn_idem (M : (alg A).Mod) (a : IdemPt e) (x : Pt M) :
    actFn M e (actFn M a.1 x) = actFn M a.1 x := by
  rw [← actFn_mul, ← hc, a.2]

/-- The map `Ae ∧ M → eM`, `(a, x) ↦ ax`. -/
def idemDesc (M : (alg A).Mod) :
    smObj (idemRight hc).carrier M.obj.carrier ⟶ (fixedMod hc M).obj.carrier :=
  smDescHom (M := (idemRight hc).carrier) (N := M.obj.carrier) (P := (fixedMod hc M).obj.carrier)
    (fun (a : IdemPt e) (x : Pt M) => (⟨actFn M a.1 x, actFn_idem hc M a x⟩ : FixedPt e M))
    (fun x => Subtype.ext (actFn_zero M x)) (fun a : IdemPt e => Subtype.ext (actFn_pt M a.1))
    (fun _ => continuous_of_discreteTopology (α := IdemPt e))
    fun a : IdemPt e => (continuous_actFn M a.1).subtype_mk _

/-- The map `eM → Ae ∧ M`, `x ↦ (e, x)`. -/
def idemSection (M : (alg A).Mod) :
    (fixedMod hc M).obj.carrier ⟶ smObj (idemRight hc).carrier M.obj.carrier :=
  homMk (fun x : FixedPt e M => sm (M := (idemRight hc).carrier) (⟨e, he⟩ : IdemPt e) x.1)
    ((continuous_sm_right (M := (idemRight hc).carrier) _).comp continuous_subtype_val)
    (sm_pt_right (M := (idemRight hc).carrier) _)

/-- In `Ae ∧_A M` the classes of `(e, ax)` and `(a, x)` agree. -/
theorem relSmashπ_idem (M : (alg A).Mod) (a : IdemPt e) (x : Pt M) :
    fn (relSmashπ (idemRight hc) M)
        (sm (M := (idemRight hc).carrier) (⟨e, he⟩ : IdemPt e) (actFn M a.1 x)) =
      fn (relSmashπ (idemRight hc) M) (sm (M := (idemRight hc).carrier) a x) := by
  have h := congr_fn (LSmashStructure.SAlgebra.relSmashπ_condition (idemRight hc) M)
    (sm (M := smObj (idemRight hc).carrier (monObj A))
      (sm (M := (idemRight hc).carrier) (N := monObj A) (⟨e, he⟩ : IdemPt e) a.1) x)
  refine Eq.trans h.symm ?_
  exact congrArg (fun b : IdemPt e => fn (relSmashπ (idemRight hc) M)
    (sm (M := (idemRight hc).carrier) b x)) (Subtype.ext ((hc a.1).symm.trans a.2))

/-- The map `Ae ∧_A M → eM`, `(a, x) ↦ ax`. -/
def idemHom (M : (alg A).Mod) : relSmash (idemRight hc) M ⟶ (fixedMod hc M).obj.carrier :=
  coequalizer.desc (idemDesc hc M)
    (hom_ext_sm (M := smObj (idemRight hc).carrier (monObj A)) (N := M.obj.carrier)
      (SmPt.ind fun a b x => Subtype.ext (actFn_mul M a.1 b x)))

/-- The value of `Ae ∧_A M → eM` at `(a, x)` is `ax`. -/
theorem fn_idemHom (M : (alg A).Mod) (a : IdemPt e) (x : Pt M) :
    fn (idemHom hc M) (fn (relSmashπ (idemRight hc) M) (sm (M := (idemRight hc).carrier) a x)) =
      (⟨actFn M a.1 x, actFn_idem hc M a x⟩ : FixedPt e M) :=
  congr_fn (coequalizer.π_desc (idemDesc hc M) _) (sm (M := (idemRight hc).carrier) a x)

/-- `Ae ∧_A M ≅ eM`. -/
def idemIso (M : (alg A).Mod) : relSmash (idemRight hc) M ≅ (fixedMod hc M).obj.carrier where
  hom := idemHom hc M
  inv := idemSection he hc M ≫ relSmashπ (idemRight hc) M
  hom_inv_id := relSmash_ext fun a x =>
    (congrArg (fn (idemSection he hc M ≫ relSmashπ (idemRight hc) M)) (fn_idemHom hc M a x)).trans
      (relSmashπ_idem he hc M a x)
  inv_hom_id := hom_ext fun x => (fn_idemHom hc M ⟨e, he⟩ x.1).trans (Subtype.ext x.2)

/-- The isomorphism `Ae ∧_A M ≅ eM` is natural in `M`. -/
theorem relSmashMap_idemHom {M N : (alg A).Mod} (f : M ⟶ N) :
    relSmashMap (idemRight hc) f ≫ idemHom hc N =
      idemHom hc M ≫ ((fixedFunctor hc).map f).hom.hom :=
  relSmash_ext fun a x =>
    ((congrArg (fn (idemHom hc N)) (Cantor.fn_relSmashMap (idemRight hc) f (sm a x))).trans
      (fn_idemHom hc N a (fn f.hom.hom x))).trans
    ((Subtype.ext (fn_actFn f a.1 x).symm).trans
      (congrArg (fn ((fixedFunctor hc).map f).hom.hom) (fn_idemHom hc M a x)).symm)

include he in
/-- `Ae ∧_A f` is a weak equivalence exactly when `ef` is. -/
theorem isWeakEquivalence_relSmashMap_idem_iff {M N : (alg A).Mod} (f : M ⟶ N) :
    Spectrum.IsWeakEquivalence (relSmashMap (idemRight hc) f).f ↔
      LSmashStructure.SAlgebra.Mod.weakEquivalences (alg A) ((fixedFunctor hc).map f) := by
  have h : (relSmashMap (idemRight hc) f).f ≫ (idemIso he hc N).hom.f =
      (idemIso he hc M).hom.f ≫ ((fixedFunctor hc).map f).hom.hom.f :=
    congrArg Monad.Algebra.Hom.f (relSmashMap_idemHom hc f)
  have hiso : ∀ M, Spectrum.IsWeakEquivalence (idemIso he hc M).hom.f := fun M =>
    have : IsIso (idemIso he hc M).hom.f :=
      inferInstanceAs (IsIso ((Monad.forget idMonad).map (idemIso he hc M).hom))
    isWeakEquivalence_of_isIso _
  exact ⟨fun hf => IsWeakEquivalence.of_precomp (hiso M) (h ▸ IsWeakEquivalence.comp hf (hiso N)),
    fun hf => IsWeakEquivalence.of_postcomp (hiso N)
      (h.symm ▸ IsWeakEquivalence.comp (hiso M) hf)⟩

/-- The inclusion `eM → M`. -/
def fixedIncl (M : (alg A).Mod) : fixedMod hc M ⟶ M :=
  modHom (M := fixedMod hc M) (fun x : FixedPt e M => x.1) continuous_subtype_val rfl
    fun _ _ => rfl

include he in
/-- The functor `M ↦ eM` keeps weak equivalences, as `eM` is a retract of `M`. -/
theorem weakEquivalences_fixedFunctor_map {M N : (alg A).Mod} {f : M ⟶ N}
    (hf : LSmashStructure.SAlgebra.Mod.weakEquivalences (alg A) f) :
    LSmashStructure.SAlgebra.Mod.weakEquivalences (alg A) ((fixedFunctor hc).map f) := by
  have key : ∀ M : (alg A).Mod, fixedIncl hc M ≫ (toFixed he hc).app M = 𝟙 _ := fun M =>
    mod_hom_ext fun x => Subtype.ext x.2
  have w : ∀ {M N : (alg A).Mod} {f g : M ⟶ N}, f = g → f.hom.hom.f = g.hom.hom.f := fun h => by
    rw [h]
  refine isWeakEquivalence_of_retract (g := f.hom.hom.f)
    { i := Arrow.homMk (fixedIncl hc M).hom.hom.f (fixedIncl hc N).hom.hom.f
        (w (mod_hom_ext fun _ => rfl : fixedIncl hc M ≫ f =
          (fixedFunctor hc).map f ≫ fixedIncl hc N))
      r := Arrow.homMk ((toFixed he hc).app M).hom.hom.f ((toFixed he hc).app N).hom.hom.f
        (w ((toFixed he hc).naturality f).symm)
      retract := ?_ } hf
  ext1
  · exact w (key M)
  · exact w (key N)

/-- The map `eM → e(eM)` is an isomorphism. -/
theorem isIso_toFixed_fixedMod (M : (alg A).Mod) : IsIso ((toFixed he hc).app (fixedMod hc M)) :=
  ⟨⟨fixedIncl hc (fixedMod hc M), mod_hom_ext fun x => Subtype.ext x.2,
    mod_hom_ext fun x => Subtype.ext x.2⟩⟩

/-- The map `eM → e(eM)` is what the functor makes of `M → eM`. -/
theorem fixedFunctor_map_toFixed (M : (alg A).Mod) :
    (fixedFunctor hc).map ((toFixed he hc).app M) = (toFixed he hc).app (fixedMod hc M) :=
  mod_hom_ext fun _ => rfl

end ComplementaryLemmas.SeparateSmash
