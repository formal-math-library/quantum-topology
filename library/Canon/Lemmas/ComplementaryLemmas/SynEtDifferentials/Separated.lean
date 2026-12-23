import Canon.Lemmas.ComplementaryLemmas.SynEtDifferentials.Vanishing
import Canon.Lemmas.ComplementaryLemmas.Syntomic.TorsionFree

/-!
# Differentials over torsion-free schemes

If `p` is a non-zero-divisor on `X`, then the presheaf of relative differentials on the small
syntomic-étale site is separated.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

namespace ComplementaryLemmas.SynEtDifferentials

/-- A differential of `B` that vanishes on `C` vanishes near the image of each prime of `C`, if `C`
is syntomic over `B`, étale where `p` is invertible, and flat over a `p`-torsion-free ring. -/
theorem exists_notMem_smul_eq_zero {A B C D : CommRingCat.{u}} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C}
    (fac : 𝟙 A ≫ h = f ≫ g) (hg : Syntomic.syntomicHom g.hom) (hh : h.hom.Flat) {p : ℕ}
    (hp : (p : A) ∈ nonZeroDivisors A) (j : C ⟶ D)
    (hj : letI := j.hom.toAlgebra; IsLocalization.Away (p : C) D)
    (hgj : (g ≫ j).hom.FormallyUnramified) (q : Ideal C) [q.IsPrime]
    {η : CommRingCat.KaehlerDifferential f} (hη : kaehlerMap fac η = 0) :
    ∃ b : B, g b ∉ q ∧ b • η = 0 := by
  algebraize [f.hom, g.hom, h.hom, j.hom, (g ≫ j).hom]
  have : IsScalarTower A B C := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom fac)
  have : IsScalarTower B C D := .of_algebraMap_eq' rfl
  have : IsLocalization.Away (p : C) D := hj
  have hBC : Algebra.IsSyntomic B C := hg
  have := hBC.finitePresentation
  obtain ⟨k, hk⟩ := Syntomic.exists_pow_smul_eq_zero (B := B) (p : C) D
  exact Syntomic.exists_notMem_smul_eq_zero hBC
    (pow_mem (Syntomic.natCast_mem_nonZeroDivisors_of_flat hh hp) k) hk q
    ((kaehlerMap_eq_map fac η).trans hη)

section

variable {U X : Scheme.{u}} {f : U ⟶ X}

/-- A morphism that is étale over an open `D` is unramified on affine opens that map into `D`. -/
theorem formallyUnramified_appLE {D : X.Opens} [Etale (f ∣_ D)] {V : X.Opens} (hV : IsAffineOpen V)
    {O : U.Opens} (hO : IsAffineOpen O) (h : O ≤ f ⁻¹ᵁ D) (e : O ≤ f ⁻¹ᵁ V) :
    (f.appLE V O e).hom.FormallyUnramified := by
  have : Etale (O.ι ≫ f) := by
    rw [← f.resLE_comp_ι h, Scheme.Hom.resLE]
    infer_instance
  have : IsAffine O := hO
  have key := (O.ι ≫ f).formallyUnramified_appLE hV (isAffineOpen_top O) (fun x _ ↦ e x.2)
  have e' : (O.ι ≫ f).appLE V ⊤ (fun x _ ↦ e x.2) = f.appLE V O e ≫ O.topIso.inv := by
    rw [Scheme.Hom.comp_appLE, Scheme.Opens.ι_appLE, Scheme.Hom.appLE, Category.assoc,
      Scheme.Opens.topIso_inv]
    exact congrArg (f.app V ≫ ·) (U.presheaf.map_comp _ _)
  rw [e', CommRingCat.hom_comp] at key
  exact (RingHom.FormallyUnramified.respectsIso.cancel_right_isIso _ _).1 key

/-- **Relative differentials are separated** for the syntomic-étale topology if `p` is a
non-zero-divisor on the base. -/
theorem eq_zero_of_forall_exists_pullback_eq_zero {p : ℕ}
    (hX : ∀ W : X.affineOpens, (p : Γ(X, W.1)) ∈ nonZeroDivisors Γ(X, W.1)) [Syntomic f]
    (ω : f.relativeDifferentials) (h : ∀ u : U, ∃ (V : Scheme.{u}) (g : V ⟶ U),
      SyntomicEtale p g ∧ u ∈ Set.range g ∧ pullback g rfl ω = 0) : ω = 0 := by
  refine Subtype.ext (funext fun c ↦ ?_)
  let I : Ideal Γ(U, c.1.1.1) :=
    LinearMap.ker (LinearMap.toSpanSingleton Γ(U, c.1.1.1) (f.kaehlerAt c) (ω.1 c))
  suffices hI : I = ⊤ by
    have h1 : (1 : Γ(U, c.1.1.1)) ∈ I := hI ▸ trivial
    rwa [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, one_smul] at h1
  by_contra hI
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hI
  let x : Spec Γ(U, c.1.1.1) := ⟨m, hm.isPrime⟩
  obtain ⟨V, g, hg, ⟨v, hv⟩, h0⟩ := h (c.1.1.2.fromSpec x)
  have hvc : g v ∈ c.1.1.1 := hv ▸ c.1.1.2.range_fromSpec.le ⟨x, rfl⟩
  obtain ⟨O, hO, hvO, hOc⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 V.isBasis_affineOpens
    (show v ∈ g ⁻¹ᵁ c.1.1.1 from hvc)
  let c' : (g ≫ f).KaehlerChart := ⟨(⟨O, hO⟩, c.1.2), hOc.trans (g.preimage_mono c.2)⟩
  have hgf : Syntomic (g ≫ f) := MorphismProperty.comp_mem @Syntomic g f hg.toSyntomic ‹_›
  have hle' : V.basicOpen (p : Γ(V, O)) ≤ g ⁻¹ᵁ U.basicOpen (p : Γ(U, ⊤)) := by
    rw [Syntomic.preimage_basicOpen_natCast, ← map_natCast (V.presheaf.map (homOfLE le_top).op).hom,
      Scheme.basicOpen_res]
    exact inf_le_right
  have := hg.etale_restrict
  obtain ⟨b, hb, hb0⟩ := exists_notMem_smul_eq_zero (f := f.appLE c.1.2.1 c.1.1.1 c.2)
    (g := g.appLE c.1.1.1 O hOc) (h := (g ≫ f).appLE c.1.2.1 O c'.2) (p := p) (η := ω.1 c)
    (by rw [Category.id_comp, Scheme.Hom.appLE_comp_appLE])
    (HasRingHomProperty.appLE @Syntomic g hg.toSyntomic c.1.1 ⟨O, hO⟩ hOc)
    (@Algebra.IsSyntomic.flat _ _ _ _ (_)
      (HasRingHomProperty.appLE @Syntomic (g ≫ f) hgf c.1.2 ⟨O, hO⟩ c'.2)) (hX c.1.2)
    (V.presheaf.map (homOfLE (V.basicOpen_le (p : Γ(V, O)))).op) (hO.isLocalization_basicOpen _)
    (by
      rw [Scheme.Hom.appLE_map]
      exact formallyUnramified_appLE c.1.1.2 (hO.basicOpen _) hle' _)
    (hO.primeIdealOf ⟨v, hvO⟩).asIdeal (by
      have := pullback_apply g rfl ω c c' hOc le_rfl
      rw [h0] at this
      exact (DFunLike.congr_fun (kaehlerMap_congr _
        (by rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_comp_appLE])) _).trans this.symm)
  have hx : c.1.1.2.primeIdealOf ⟨g v, hvc⟩ = x :=
    c.1.1.2.fromSpec.isOpenEmbedding.injective ((c.1.1.2.fromSpec_primeIdealOf _).trans hv)
  have hq := IsAffineOpen.comap_primeIdealOf_appLE _ c.1.1.2 _ hO hOc hvO
  rw [hx] at hq
  refine hb (?_ : b ∈ ((hO.primeIdealOf ⟨v, hvO⟩).comap (g.appLE c.1.1.1 O hOc).hom).asIdeal)
  rw [hq]
  exact hle hb0

end

/-- **Relative differentials embed into the sheaf that they generate** if `p` is a non-zero-divisor
on the base: a differential that is locally zero is zero. -/
theorem eq_zero_of_mem_synEtTopology {X : Scheme.{u}} {p : ℕ}
    (hX : ∀ W : X.affineOpens, (p : Γ(X, W.1)) ∈ nonZeroDivisors Γ(X, W.1)) (U : X.SynEt p)
    (ω : U.hom.relativeDifferentials) {S : Sieve U} (hS : S ∈ X.synEtTopology p U)
    (h : ∀ (V : X.SynEt p) (g : V ⟶ U), S g →
      pullback g.left (MorphismProperty.Over.w g) ω = 0) : ω = 0 := by
  have hU : SyntomicEtale p U.hom := U.prop
  have key {V : Scheme.{u}} {f' : V ⟶ X} (g : V ⟶ U.left) (hg : g ≫ U.hom = f')
      (h0 : pullback g hg ω = 0) : pullback g rfl ω = 0 := by
    subst hg
    exact h0
  refine eq_zero_of_forall_exists_pullback_eq_zero (p := p) hX ω fun u ↦ ?_
  obtain ⟨V, g, hg, hgp, hu⟩ := Syntomic.mem_synEtTopology_iff.1 hS u
  exact ⟨V.left, g.left, hgp, hu, key g.left _ (h V g hg)⟩

/-- If `p` is a non-zero-divisor in `A`, then it is one on each affine open of `Spec A`. -/
theorem natCast_mem_nonZeroDivisors_of_spec {A : CommRingCat.{u}} {p : ℕ}
    (hp : (p : A) ∈ nonZeroDivisors A) (W : (Spec A).affineOpens) :
    (p : Γ(Spec A, W.1)) ∈ nonZeroDivisors Γ(Spec A, W.1) :=
  Syntomic.natCast_mem_nonZeroDivisors_of_flat
    ((𝟙 (Spec A) : Spec A ⟶ Spec A).flat_appLE (isAffineOpen_top _) W.2 le_top)
    (Syntomic.natCast_mem_nonZeroDivisors_of_flat (RingHom.Flat.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv)) hp)

end ComplementaryLemmas.SynEtDifferentials
