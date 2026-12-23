import Canon.Algebra.PDG.Triangle
import Canon.Lemmas.PDG.Derived.Fractions
import Canon.Lemmas.PDG.Derived.GroundField
import Canon.Lemmas.PDG.Derived.QuasiIso
import Canon.Lemmas.PDG.Morita.GroundAlg
import Mathlib.CategoryTheory.Localization.CalculusOfFractions

/-!
# Isomorphisms in the derived category of a p-DG algebra

A morphism of p-DG modules over a field becomes invertible in the derived category exactly when it
is a quasi-isomorphism, so two p-DG modules are isomorphic there exactly when both have a
quasi-isomorphism to a common third, and a module is zero there exactly when it is acyclic.
-/

noncomputable section

open CategoryTheory Limits PDG

namespace Checks.PDGDerived

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}
  {M N : Mod A}

omit [CharP k p] in
/-- Along the structure map of `A` the restriction keeps all elements. -/
theorem mem_cut_unitHom (M : Mod A) (m : M.carrier) : m ∈ M.cut (Ground.unitHom A) := by
  rw [Mod.mem_cut, Ground.unitHom_map_one, one_smul]

/-- An element of a p-DG module as one of its underlying `p`-complex. -/
def toComplex (M : Mod A) : M.carrier →ₗ[k] (M.restrict (Ground.unitHom A)).carrier :=
  LinearMap.id.codRestrict _ (mem_cut_unitHom M)

omit [CharP k p] in
/-- A homotopy of the underlying `p`-complexes is one over the ground field. -/
theorem isNullHomotopic_of_restrict {f : M.carrier → N.carrier}
    {g : (M.restrict (Ground.unitHom A)).carrier → (N.restrict (Ground.unitHom A)).carrier}
    (hg : IsNullHomotopic (Ground.alg k p δ).carrier (M := M.restrict (Ground.unitHom A))
      (N := N.restrict (Ground.unitHom A)) g) (hfg : ∀ m, f m = (g (toComplex M m)).1) :
    IsNullHomotopic k (M := M) (N := N) f := by
  obtain ⟨h, hdeg, hh⟩ := hg
  refine ⟨(N.cut (Ground.unitHom A)).subtype ∘ₗ (h.restrictScalars k) ∘ₗ toComplex M,
    fun i m hm => hdeg i (toComplex M m) hm, fun m => ?_⟩
  rw [hfg, hh]
  refine (AddSubmonoidClass.coe_finsetSum _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [N.restrict_d_pow]
  exact congrArg _ (congrArg (fun x => (h x).1) (Subtype.ext (M.restrict_d_pow _ _ _)))

omit [CharP k p] in
/-- A morphism of p-DG modules that has an inverse on the underlying `p`-complexes up to homotopy
is a quasi-isomorphism. -/
theorem isQuasiIso_of_isIso_restrict {f : M ⟶ N}
    (h : IsIso ((toHomotopy (Ground.alg k p δ)).map ((restrictMod (Ground.unitHom A)).map f))) :
    IsQuasiIso f := by
  obtain ⟨g', h₁, h₂⟩ := h
  obtain ⟨g, rfl⟩ := (toHomotopy (Ground.alg k p δ)).map_surjective g'
  rw [← Functor.map_comp, ← (toHomotopy _).map_id, functor_map_eq_iff] at h₁ h₂
  exact ⟨(M.cut (Ground.unitHom A)).subtype ∘ₗ Mod.Hom.base g ∘ₗ toComplex N,
    fun i n hn => g.map_mem i (toComplex N n) hn,
    fun n => congrArg Subtype.val (g.map_d (toComplex N n)),
    isNullHomotopic_of_restrict h₁ fun m => rfl, isNullHomotopic_of_restrict h₂ fun n => rfl⟩

omit [CharP k p] in
/-- A morphism of p-DG modules becomes invertible in the derived category exactly when it is a
quasi-isomorphism. -/
theorem isIso_toDerivedMap_iff (f : M ⟶ N) : IsIso (toDerivedMap f) ↔ IsQuasiIso f := by
  refine ⟨fun h => ?_, fun h => Localization.inverts (derivedQ A) (quasiIso A) _ ⟨f, h, rfl⟩⟩
  have e := eqToIso (Localization.Construction.fac
    (restrictHomotopy (Ground.unitHom A) ⋙ derivedQ (Ground.alg k p δ))
    fun _ _ f hf => (quasiIso _).Q_inverts _ (quasiIso_restrict (Ground.unitHom A) f hf))
  have := Ground.isEquivalence_derivedQ (Ground.bijective_algebraMap k p δ)
  have h₁ : IsIso ((derivedQ A ⋙ restrictDerived (Ground.unitHom A)).map ((toHomotopy A).map f)) :=
    inferInstanceAs (IsIso ((restrictDerived (Ground.unitHom A)).map (toDerivedMap f)))
  have h₂ : IsIso ((restrictHomotopy (Ground.unitHom A) ⋙ derivedQ (Ground.alg k p δ)).map
      ((toHomotopy A).map f)) := (NatIso.isIso_map_iff e _).1 h₁
  have h₃ : IsIso ((derivedQ (Ground.alg k p δ)).map ((toHomotopy (Ground.alg k p δ)).map
      ((restrictMod (Ground.unitHom A)).map f))) := h₂
  exact isQuasiIso_of_isIso_restrict (isIso_of_reflects_iso _ (derivedQ (Ground.alg k p δ)))

/-- Two p-DG modules are isomorphic in the derived category exactly when each has a
quasi-isomorphism to a common third. -/
theorem nonempty_toDerived_iso_iff :
    Nonempty (toDerived M ≅ toDerived N) ↔
      ∃ (P : Mod A) (f : M ⟶ P) (g : N ⟶ P), IsQuasiIso f ∧ IsQuasiIso g := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction (derivedQ A) (quasiIso A) e.hom
    obtain ⟨g, hg, hgs⟩ := φ.hs
    obtain ⟨f, hf⟩ := (toHomotopy A).map_surjective φ.f
    refine ⟨φ.Y'.as, f, g, (isIso_toDerivedMap_iff f).1 ?_, hg⟩
    have h := φ.map_comp_map_s (derivedQ A) (Localization.inverts _ _)
    rw [← hφ] at h
    have hs : IsIso ((derivedQ A).map φ.s) := Localization.inverts _ _ _ φ.hs
    have : IsIso ((derivedQ A).map φ.f) := h ▸ IsIso.comp_isIso' e.isIso_hom hs
    rwa [← hf] at this
  · rintro ⟨P, f, g, hf, hg⟩
    have := (isIso_toDerivedMap_iff f).2 hf
    have := (isIso_toDerivedMap_iff g).2 hg
    exact ⟨asIso (toDerivedMap f) ≪≫ (asIso (toDerivedMap g)).symm⟩

/-- A p-DG module is zero in the derived category exactly when it is acyclic: the map to the zero
module, or the one from it, is a quasi-isomorphism. -/
theorem isZero_toDerived_iff :
    (IsZero (toDerived M) ↔ IsQuasiIso (0 : M ⟶ Mod.zero A)) ∧
      (IsZero (toDerived M) ↔ IsQuasiIso (0 : Mod.zero A ⟶ M)) := by
  have h0 : IsZero (toDerived (Mod.zero A)) :=
    (toHomotopy A ⋙ derivedQ A).map_isZero
      ((IsZero.iff_id_eq_zero _).2 (Mod.hom_ext fun _ => Subsingleton.elim _ _))
  rw [← isIso_toDerivedMap_iff, ← isIso_toDerivedMap_iff]
  refine ⟨⟨fun h => ?_, fun h => h0.of_iso (asIso (toDerivedMap (0 : M ⟶ Mod.zero A)))⟩,
    ⟨fun h => ?_, fun h => h0.of_iso (asIso (toDerivedMap (0 : Mod.zero A ⟶ M))).symm⟩⟩
  · exact ⟨h0.to_ _, h.eq_of_src _ _, h0.eq_of_src _ _⟩
  · exact ⟨h.to_ _, h0.eq_of_src _ _, h.eq_of_src _ _⟩

end Checks.PDGDerived
