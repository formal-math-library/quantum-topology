import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.StupidTrunc

/-!
# Quasi-isomorphisms of complexes of modules, elementwise

A morphism of complexes of modules is a quasi-isomorphism in a degree if and only if every cycle
of the target is, up to a boundary, the image of a cycle of the source, and a cycle of the source
whose image is a boundary is itself a boundary.
-/

universe v u

open CategoryTheory Limits

namespace CategoryTheory.ShortComplex

variable {R : Type u} [Ring R] {S T : ShortComplex (ModuleCat.{v} R)}

/-- A morphism of short complexes of modules is a quasi-isomorphism if and only if it is
bijective on cycles modulo boundaries, stated with elements. -/
theorem moduleCat_quasiIso_iff (φ : S ⟶ T) :
    QuasiIso φ ↔
      (∀ z : T.X₂, T.g z = 0 → ∃ (x : S.X₂) (w : T.X₁), S.g x = 0 ∧ z = φ.τ₂ x + T.f w) ∧
        (∀ (x : S.X₂) (w : T.X₁), S.g x = 0 → φ.τ₂ x = T.f w → ∃ y : S.X₁, x = S.f y) := by
  have hK : ∀ x : LinearMap.ker S.g.hom, φ.τ₂ x.1 ∈ LinearMap.ker T.g.hom := fun x => by
    have := ConcreteCategory.congr_hom φ.comm₂₃ x.1
    have hx : S.g x.1 = 0 := x.2
    simp_all
  let ψ : LinearMap.ker S.g.hom →ₗ[R] LinearMap.ker T.g.hom :=
    LinearMap.codRestrict _ (φ.τ₂.hom ∘ₗ Submodule.subtype _) hK
  have hψ : LinearMap.range S.moduleCatToCycles ≤
      (LinearMap.range T.moduleCatToCycles).comap ψ := by
    rintro _ ⟨y, rfl⟩
    exact ⟨φ.τ₁ y, Subtype.ext (ConcreteCategory.congr_hom φ.comm₁₂ y)⟩
  let γ : LeftHomologyMapData φ S.moduleCatLeftHomologyData T.moduleCatLeftHomologyData :=
    { φK := ModuleCat.ofHom ψ
      φH := ModuleCat.ofHom (Submodule.mapQ _ _ ψ hψ)
      commi := rfl
      commf' := by
        refine ModuleCat.hom_ext (LinearMap.ext fun y => Subtype.ext ?_)
        exact (ConcreteCategory.congr_hom φ.comm₁₂ y).symm
      commπ := rfl }
  rw [γ.quasiIso_iff, ConcreteCategory.isIso_iff_bijective]
  constructor
  · rintro ⟨hinj, hsurj⟩
    constructor
    · intro z hz
      obtain ⟨c, hc⟩ := hsurj (Submodule.Quotient.mk (⟨z, hz⟩ : LinearMap.ker T.g.hom))
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨w, hw⟩ := (Submodule.Quotient.eq _).mp hc.symm
      refine ⟨x.1, w, x.2, ?_⟩
      have : T.f w = z - φ.τ₂ x.1 := congrArg Subtype.val hw
      rw [this]
      abel
    · intro x w hx hw
      have h₀ : γ.φH (Submodule.Quotient.mk (⟨x, hx⟩ : LinearMap.ker S.g.hom)) = γ.φH 0 := by
        rw [map_zero]
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, Subtype.ext hw.symm⟩
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp (hinj h₀)
      exact ⟨y, (congrArg Subtype.val hy).symm⟩
  · rintro ⟨hsurj, hinj⟩
    constructor
    · refine (injective_iff_map_eq_zero γ.φH.hom).mpr fun c hc => ?_
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp hc
      obtain ⟨y, hy⟩ := hinj x.1 w x.2 (congrArg Subtype.val hw).symm
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, Subtype.ext hy.symm⟩
    · intro c
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨x, w, hx, hz⟩ := hsurj z.1 z.2
      refine ⟨Submodule.Quotient.mk (⟨x, hx⟩ : LinearMap.ker S.g.hom), ?_⟩
      refine (Submodule.Quotient.eq _).mpr ⟨-w, Subtype.ext ?_⟩
      change T.f (-w) = φ.τ₂ x - z.1
      rw [hz, map_neg]
      abel

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex (ModuleCat.{v} R) c}

/-- A morphism of complexes of modules is a quasi-isomorphism in degree `j` if and only if it is
bijective on cycles modulo boundaries there, stated with elements. -/
theorem moduleCat_quasiIsoAt_iff (φ : K ⟶ L) (i j k : ι) (hi : c.prev j = i)
    (hk : c.next j = k) :
    QuasiIsoAt φ j ↔
      (∀ z : L.X j, L.d j k z = 0 →
          ∃ (x : K.X j) (w : L.X i), K.d j k x = 0 ∧ z = φ.f j x + L.d i j w) ∧
        (∀ (x : K.X j) (w : L.X i), K.d j k x = 0 → φ.f j x = L.d i j w →
          ∃ y : K.X i, x = K.d i j y) := by
  rw [quasiIsoAt_iff' φ i j k hi hk]
  exact ShortComplex.moduleCat_quasiIso_iff _

end HomologicalComplex

namespace CategoryTheory.ShortComplex

variable {R : Type u} [Ring R] (S : ShortComplex (ModuleCat.{v} R))

/-- If the homology of a short complex of modules is finitely generated, finitely many cycles
generate all cycles modulo boundaries. -/
theorem exists_fg_cycles_le (h : Module.Finite R S.homology) :
    ∃ N : Submodule R S.X₂, N.FG ∧ N ≤ LinearMap.ker S.g.hom ∧
      LinearMap.ker S.g.hom ≤ N ⊔ LinearMap.range S.f.hom := by
  have hH : Module.Finite R (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    Module.Finite.equiv S.moduleCatHomologyIso.toLinearEquiv
  obtain ⟨s, hs⟩ := hH.fg_top
  choose g hg using Submodule.Quotient.mk_surjective (LinearMap.range S.moduleCatToCycles)
  have hfin : ((fun q => (g q).1) '' (s : Set _)).Finite := s.finite_toSet.image _
  refine ⟨Submodule.span R ((fun q => (g q).1) '' (s : Set _)),
    ⟨hfin.toFinset, by rw [hfin.coe_toFinset]⟩, ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨q, -, rfl⟩
    exact (g q).2
  · intro z hz
    let M := Submodule.span R (g '' (s : Set _))
    have hM : M.map (LinearMap.range S.moduleCatToCycles).mkQ = ⊤ := by
      rw [Submodule.map_span, ← Set.image_comp, ← hs]
      congr 1
      exact (Set.image_congr fun q _ => hg q).trans (Set.image_id' _)
    obtain ⟨m, hm, hmz⟩ : Submodule.Quotient.mk (⟨z, hz⟩ : LinearMap.ker S.g.hom) ∈
        M.map (LinearMap.range S.moduleCatToCycles).mkQ := by
      rw [hM]; trivial
    obtain ⟨w, hw⟩ := (Submodule.Quotient.eq _).mp hmz
    have hm' : m.1 ∈ Submodule.span R ((fun q => (g q).1) '' (s : Set _)) := by
      have := Submodule.mem_map_of_mem (f := (LinearMap.ker S.g.hom).subtype) hm
      rw [Submodule.map_span, ← Set.image_comp] at this
      exact this
    have hwz : S.f w = m.1 - z := congrArg Subtype.val hw
    have : z = m.1 + -(S.f w) := by rw [hwz]; abel
    rw [this]
    exact Submodule.add_mem_sup hm' (Submodule.neg_mem _ (LinearMap.mem_range_self _ w))

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{v} R) c)

/-- If the homology of a complex of modules in degree `j` is finitely generated, finitely many
cycles of degree `j` generate all cycles modulo boundaries. -/
theorem exists_fg_cycles_le {i j k : ι} (hi : c.prev j = i) (hk : c.next j = k)
    (h : Module.Finite R (K.homology j)) :
    ∃ N : Submodule R (K.X j), N.FG ∧ N ≤ LinearMap.ker (K.d j k).hom ∧
      LinearMap.ker (K.d j k).hom ≤ N ⊔ LinearMap.range (K.d i j).hom := by
  subst hi hk
  exact (K.sc j).exists_fg_cycles_le h

variable {ι' : Type*} {c' : ComplexShape ι'}
  (L : HomologicalComplex (ModuleCat.{v} R) c') (e : c.Embedding c') [e.IsRelIff]

/-- A complex supported in the image of an embedding of complex shapes is the extension by zero
of its restriction. -/
theorem nonempty_stupidTrunc_iso [L.IsStrictlySupported e] :
    Nonempty (L.stupidTrunc e ≅ L) := by
  classical
  refine ⟨Hom.isoOfComponents (fun i' =>
    if h : ∃ i, e.f i = i' then L.stupidTruncXIso e h.choose_spec
    else (L.isZero_stupidTrunc_X e i' (not_exists.mp h)).iso
      (L.isZero_X_of_isStrictlySupported e i' (not_exists.mp h))) fun i' j' _ => ?_⟩
  by_cases hi : ∃ i, e.f i = i'
  swap
  · exact (L.isZero_stupidTrunc_X e i' (not_exists.mp hi)).eq_of_src _ _
  by_cases hj : ∃ j, e.f j = j'
  swap
  · exact (L.isZero_X_of_isStrictlySupported e j' (not_exists.mp hj)).eq_of_tgt _ _
  rw [dif_pos hi, dif_pos hj]
  have key : ∀ (a b : ι) (ha : e.f a = i') (hb : e.f b = j'),
      (L.stupidTruncXIso e ha).hom ≫ L.d i' j' =
        (L.stupidTrunc e).d i' j' ≫ (L.stupidTruncXIso e hb).hom := by
    intro a b ha hb
    subst ha hb
    dsimp only [stupidTrunc, stupidTruncXIso, Iso.trans_hom, eqToIso.hom, eqToHom_refl]
    rw [(L.restriction e).extend_d_eq e rfl rfl]
    erw [Category.comp_id, Category.comp_id]
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  exact key _ _ hi.choose_spec hj.choose_spec

end HomologicalComplex
