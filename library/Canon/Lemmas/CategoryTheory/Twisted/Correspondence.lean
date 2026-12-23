/-
Natural correspondences between morphisms, extended to twisted complexes.
-/
import Canon.Lemmas.CategoryTheory.Twisted.InclusionNatural
import Canon.Lemmas.CategoryTheory.Twisted.ModulesHom
import Canon.Lemmas.CategoryTheory.Twisted.Transport

/-!
# Correspondences on twisted complexes

Let `F : E ⥤ C` and `G : E ⥤ D` be monoidal dg functors.  If the contravariant functors
`Hom (F w, a)` and `Hom (G w, b)` are linked by quasi-isomorphisms, their extensions to twisted
complexes have the same homology.

## Main definitions

* `CategoryTheory.ChainDGCategory.cospanRelation`, `CategoryTheory.ChainDGCategory.compRelation`:
  cycles with homologous images, and the composition of relations.

## Main results

* `CategoryTheory.TwistedComplexes.exists_isCorrespondence`
-/

universe t u

noncomputable section

namespace CategoryTheory

open ChainFactorization ChainFactorization.DerivedExtension

namespace ChainDGCategory

section Relations

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] (dM : M →ₗ[R] M) (dN : N →ₗ[R] N) (dP : P →ₗ[R] P)

/-- Cycles with homologous images. -/
def cospanRelation (f : M →ₗ[R] P) (g : N →ₗ[R] P) : Submodule R (M × N) :=
  (LinearMap.ker dM).prod (LinearMap.ker dN) ⊓
    (LinearMap.range dP).comap (f.coprod (-g))

variable {dM dN dP}

theorem mem_cospanRelation {f : M →ₗ[R] P} {g : N →ₗ[R] P} {x : M} {y : N} :
    (x, y) ∈ cospanRelation dM dN dP f g ↔
      (dM x = 0 ∧ dN y = 0) ∧ f x - g y ∈ LinearMap.range dP := by
  simp [cospanRelation, sub_eq_add_neg]

theorem IsHomologyRelation.cospan (hM : ∀ x, dM (dM x) = 0) (hN : ∀ x, dN (dN x) = 0)
    {f : M →ₗ[R] P} {g : N →ₗ[R] P} (hf : IsHomologyIso dM dP f) (hg : IsHomologyIso dN dP g) :
    IsHomologyRelation dM dN (cospanRelation dM dN dP f g) := by
  have hf' (x) : f (dM x) = dP (f x) := LinearMap.congr_fun hf.1 x
  have hg' (x) : g (dN x) = dP (g x) := LinearMap.congr_fun hg.1 x
  refine ⟨fun h => (mem_cospanRelation.1 h).1, fun {x} hx => ?_, fun {y} hy => ?_,
    fun {x y} h => ?_, ?_⟩
  · obtain ⟨y, hy, h⟩ := hg.2.2 (f x) (by rw [← hf', hx, map_zero])
    exact ⟨y, mem_cospanRelation.2 ⟨⟨hx, hy⟩, h⟩⟩
  · obtain ⟨x, hx, h⟩ := hf.2.2 (g y) (by rw [← hg', hy, map_zero])
    exact ⟨x, mem_cospanRelation.2 ⟨⟨hx, hy⟩, by simpa using neg_mem h⟩⟩
  · obtain ⟨⟨hx, hy⟩, h⟩ := mem_cospanRelation.1 h
    constructor
    · rintro ⟨a, rfl⟩
      refine hg.2.1 y hy ?_
      simpa [hf'] using sub_mem (LinearMap.mem_range_self dP (f a)) h
    · rintro ⟨a, rfl⟩
      refine hf.2.1 x hx ?_
      simpa [hg'] using add_mem h (LinearMap.mem_range_self dP (g a))
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine mem_cospanRelation.2 ⟨⟨hM a, hN b⟩, ?_⟩
    rw [hf', hg', ← map_sub]
    exact LinearMap.mem_range_self _ _

/-- The composition of relations. -/
def compRelation (ρ : Submodule R (M × N)) (σ : Submodule R (N × P)) : Submodule R (M × P) where
  carrier := {x | ∃ y, (x.1, y) ∈ ρ ∧ (y, x.2) ∈ σ}
  add_mem' := fun ⟨y, h, h'⟩ ⟨z, k, k'⟩ => ⟨y + z, add_mem h k, add_mem h' k'⟩
  zero_mem' := ⟨0, zero_mem ρ, zero_mem σ⟩
  smul_mem' c _ := fun ⟨y, h, h'⟩ => ⟨c • y, ρ.smul_mem c h, σ.smul_mem c h'⟩

theorem IsHomologyRelation.comp {ρ : Submodule R (M × N)} {σ : Submodule R (N × P)}
    (hρ : IsHomologyRelation dM dN ρ) (hσ : IsHomologyRelation dN dP σ) :
    IsHomologyRelation dM dP (compRelation ρ σ) where
  closed := fun ⟨_, h, h'⟩ => ⟨(hρ.closed h).1, (hσ.closed h').2⟩
  exists_right hx := by
    obtain ⟨y, hy⟩ := hρ.exists_right hx
    exact (hσ.exists_right (hρ.closed hy).2).imp fun z hz => ⟨y, hy, hz⟩
  exists_left hz := by
    obtain ⟨y, hy⟩ := hσ.exists_left hz
    exact (hρ.exists_left (hσ.closed hy).1).imp fun x hx => ⟨y, hx, hy⟩
  mem_range_iff := fun ⟨_, h, h'⟩ => (hρ.mem_range_iff h).trans (hσ.mem_range_iff h')
  mem hx hy := ⟨0, hρ.mem hx (zero_mem _), hσ.mem (zero_mem _) hy⟩

theorem d_symm_eq_zero_iff (φ : M ≃ₗ[R] N) (hφ : ∀ x, φ (dM x) = dN (φ x)) {x : N} :
    dM (φ.symm x) = 0 ↔ dN x = 0 := by
  rw [← φ.map_eq_zero_iff, hφ, φ.apply_symm_apply]

theorem symm_mem_range_iff (φ : M ≃ₗ[R] N) (hφ : ∀ x, φ (dM x) = dN (φ x)) {x : N} :
    φ.symm x ∈ LinearMap.range dM ↔ x ∈ LinearMap.range dN := by
  rw [LinearMap.mem_range, LinearMap.mem_range, φ.surjective.exists]
  exact exists_congr fun a => by rw [← hφ, φ.eq_symm_apply]

/-- A relation that is an isomorphism on homology, in other coordinates. -/
theorem IsHomologyRelation.comap {M' N' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N']
    [Module R N'] {dM' : M' →ₗ[R] M'} {dN' : N' →ₗ[R] N'} {ρ : Submodule R (M × N)}
    (h : IsHomologyRelation dM dN ρ) (φ : M ≃ₗ[R] M') (ψ : N ≃ₗ[R] N')
    (hφ : ∀ x, φ (dM x) = dM' (φ x)) (hψ : ∀ x, ψ (dN x) = dN' (ψ x)) :
    IsHomologyRelation dM' dN' (ρ.comap (φ.symm.toLinearMap.prodMap ψ.symm.toLinearMap)) where
  closed hxy := (h.closed hxy).imp (d_symm_eq_zero_iff φ hφ).1 (d_symm_eq_zero_iff ψ hψ).1
  exists_right hx := (h.exists_right ((d_symm_eq_zero_iff φ hφ).2 hx)).imp' ψ fun y hy => by
    simpa using hy
  exists_left hy := (h.exists_left ((d_symm_eq_zero_iff ψ hψ).2 hy)).imp' φ fun x hx => by
    simpa using hx
  mem_range_iff hxy := (symm_mem_range_iff φ hφ).symm.trans
    ((h.mem_range_iff hxy).trans (symm_mem_range_iff ψ hψ))
  mem hx hy := h.mem ((symm_mem_range_iff φ hφ).2 hx) ((symm_mem_range_iff ψ hψ).2 hy)

end Relations

section Modules

variable {R : Type*} [CommRing R] {T : Type*} [Category* T] [Preadditive T] [Linear R T]
  [ChainDGCategory R T] {P Q S : ContravariantFunctor R T} {X Y : T} {e : X ⟶ Y}

theorem d_act_of_closed (he : d X Y e = 0) (x : P.obj Y) :
    P.d X (P.act e x) = P.act e (P.d Y x) := by
  induction x using ContravariantFunctor.obj_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | homogeneous n x hx => rw [P.d_act e hx, he, map_zero, LinearMap.zero_apply, smul_zero, add_zero]

/-- Closed morphisms keep the relation of cycles with homologous images. -/
theorem cospanRelation_act (f : ContravariantFunctor.Hom P S) (g : ContravariantFunctor.Hom Q S)
    (he : d X Y e = 0) {x : P.obj Y} {y : Q.obj Y}
    (h : (x, y) ∈ cospanRelation (P.d Y) (Q.d Y) (S.d Y) (f.app Y) (g.app Y)) :
    (P.act e x, Q.act e y) ∈ cospanRelation (P.d X) (Q.d X) (S.d X) (f.app X) (g.app X) := by
  obtain ⟨⟨hx, hy⟩, v, hv⟩ := mem_cospanRelation.1 h
  refine mem_cospanRelation.2 ⟨⟨by rw [d_act_of_closed he, hx, map_zero],
    by rw [d_act_of_closed he, hy, map_zero]⟩, S.act e v, ?_⟩
  rw [d_act_of_closed he, hv, map_sub, f.app_act, g.app_act]

end Modules

end ChainDGCategory

namespace TwistedComplexes

open ChainDGCategory
open ContravariantFunctor (homValue homValue_act homValue_d app_inclusionValue)

variable {K : Type u} [CommRing K] {E : Type u} [Category.{u} E] [Preadditive E] [Linear K E]
  [ChainDGCategory K E] [DGSymmetricMonoidalCategory K E] {C : Type u} [Category.{u} C]
  [Preadditive C] [Linear K C] [ChainDGCategory K C] [DGSymmetricMonoidalCategory K C]
  {D : Type u} [Category.{u} D] [Preadditive D] [Linear K D] [ChainDGCategory K D]
  [DGSymmetricMonoidalCategory K D]

theorem homValue_symm_comp (F : DGSymmetricMonoidalFunctor K E C) (a : C)
    {X Y : TwistedComplexes.{t} K E} (φ : X ⟶ Y) (x : (map F).obj Y ⟶ (inclusion K C).obj a) :
    (homValue F a X).symm ((map F).map φ ≫ x) =
      (homFunctor F a).twistedComplexes.act φ ((homValue F a Y).symm x) := by
  rw [LinearEquiv.symm_apply_eq, homValue_act, LinearEquiv.apply_symm_apply]

theorem homValue_inclusion (F : DGSymmetricMonoidalFunctor K E C) (a : C) {w : E}
    (x : (homFunctor F a).twistedComplexes.obj ((inclusion.{t} K E).obj w)) :
    homValue F a _ x = (inclusionIso F w).hom ≫
      (inclusion K C).map ((homFunctor F a).inclusionValue w x) := by
  refine Eq.trans ?_ (Category.id_comp (obj := Sums.{t} K (Shifted C)) _).symm
  rfl

theorem mem_cospanRelation_inclusion {P Q S : ContravariantFunctor.{u, u, u, u} K E}
    (f : ContravariantFunctor.Hom P S) (g : ContravariantFunctor.Hom Q S) {w : E}
    {x : P.twistedComplexes.obj ((inclusion.{t} K E).obj w)}
    {y : Q.twistedComplexes.obj ((inclusion.{t} K E).obj w)}
    (h : (P.inclusionValue w x, Q.inclusionValue w y) ∈
      cospanRelation (P.d w) (Q.d w) (S.d w) (f.app w) (g.app w)) :
    (x, y) ∈ cospanRelation (P.twistedComplexes.d _) (Q.twistedComplexes.d _)
      (S.twistedComplexes.d _) (f.twistedComplexes.app _) (g.twistedComplexes.app _) := by
  obtain ⟨⟨hx, hy⟩, v, hv⟩ := mem_cospanRelation.1 h
  obtain ⟨v, rfl⟩ := (S.inclusionValue_bijective (a := w)).2 v
  refine mem_cospanRelation.2 ⟨⟨?_, ?_⟩, v, ?_⟩
  · exact P.inclusionValue_bijective.1 (by rw [P.inclusionValue_d, hx, map_zero])
  · exact Q.inclusionValue_bijective.1 (by rw [Q.inclusionValue_d, hy, map_zero])
  · exact S.inclusionValue_bijective.1 (by
      rw [S.inclusionValue_d, hv, map_sub, ← app_inclusionValue, ← app_inclusionValue])

variable (F : DGSymmetricMonoidalFunctor K E C) (G : DGSymmetricMonoidalFunctor K E D) (a : C)
  (b : D)

/-- **Correspondences extend to twisted complexes.** If the contravariant functors `Hom (F w, a)`
and `Hom (G w, b)` are linked by quasi-isomorphisms, the morphisms from `F X` to `a` and those from
`G X` to `b` have the same homology, naturally in the twisted complex `X`. At an object `w` linked
cycles correspond. -/
theorem exists_isCorrespondence {N₁ N₂ N₃ : ContravariantFunctor.{u, u, u, u} K E}
    (r₁ : ContravariantFunctor.Hom (homFunctor F a) N₁) (r₂ : ContravariantFunctor.Hom N₂ N₁)
    (r₃ : ContravariantFunctor.Hom N₂ N₃) (r₄ : ContravariantFunctor.Hom (homFunctor G b) N₃)
    (h₁ : ∀ w, IsHomologyIso (d (F.obj w) a) (N₁.d w) (r₁.app w))
    (h₂ : ∀ w, IsHomologyIso (N₂.d w) (N₁.d w) (r₂.app w))
    (h₃ : ∀ w, IsHomologyIso (N₂.d w) (N₃.d w) (r₃.app w))
    (h₄ : ∀ w, IsHomologyIso (d (G.obj w) b) (N₃.d w) (r₄.app w)) :
    ∃ ρ : ∀ X, Submodule K (((map F).obj X ⟶ (inclusion.{t} K C).obj a) ×
      ((map G).obj X ⟶ (inclusion.{t} K D).obj b)),
      IsCorrespondence (R := K) (map F).toFunctor (map G).toFunctor
        (fun X => ∃ r, Twisted.HasRank X r) ρ ∧
      ∀ (w : E) (x : F.obj w ⟶ a) (y : G.obj w ⟶ b) (z : N₂.obj w), d _ _ x = 0 → d _ _ y = 0 →
        N₂.d w z = 0 → r₂.app w z - r₁.app w x ∈ LinearMap.range (N₁.d w) →
        r₃.app w z - r₄.app w y ∈ LinearMap.range (N₃.d w) →
        ((inclusionIso F w).hom ≫ (inclusion K C).map x,
          (inclusionIso G w).hom ≫ (inclusion K D).map y) ∈ ρ ((inclusion K E).obj w) := by
  let σ (X : TwistedComplexes.{t} K E) := compRelation
    (cospanRelation ((homFunctor F a).twistedComplexes.d X) (N₂.twistedComplexes.d X)
      (N₁.twistedComplexes.d X) (r₁.twistedComplexes.app X) (r₂.twistedComplexes.app X))
    (cospanRelation (N₂.twistedComplexes.d X) ((homFunctor G b).twistedComplexes.d X)
      (N₃.twistedComplexes.d X) (r₃.twistedComplexes.app X) (r₄.twistedComplexes.app X))
  refine ⟨fun X => (σ X).comap ((homValue F a X).symm.toLinearMap.prodMap
    (homValue G b X).symm.toLinearMap), ⟨?_, ?_⟩, ?_⟩
  · rintro X ⟨r, hX⟩
    have h₁ := IsHomologyRelation.cospan (homFunctor F a).twistedComplexes.d_d
      N₂.twistedComplexes.d_d (r₁.isHomologyIso_twistedComplexes hX fun i => h₁ _)
      (r₂.isHomologyIso_twistedComplexes hX fun i => h₂ _)
    have h₃ := IsHomologyRelation.cospan N₂.twistedComplexes.d_d
      (homFunctor G b).twistedComplexes.d_d (r₃.isHomologyIso_twistedComplexes hX fun i => h₃ _)
      (r₄.isHomologyIso_twistedComplexes hX fun i => h₄ _)
    exact (h₁.comp h₃).comap (homValue F a X) (homValue G b X) homValue_d homValue_d
  · rintro X Y e x y he ⟨z, hxz, hzy⟩
    have h : ((homFunctor F a).twistedComplexes.act e ((homValue F a Y).symm x), _) ∈ _ :=
      cospanRelation_act r₁.twistedComplexes r₂.twistedComplexes he hxz
    have h' : (_, (homFunctor G b).twistedComplexes.act e ((homValue G b Y).symm y)) ∈ _ :=
      cospanRelation_act r₃.twistedComplexes r₄.twistedComplexes he hzy
    rw [← homValue_symm_comp] at h h'
    exact ⟨N₂.twistedComplexes.act e z, h, h'⟩
  · intro w x y z hx hy hz h h'
    obtain ⟨x, rfl⟩ := ((homFunctor F a).inclusionValue_bijective (a := w)).2 x
    obtain ⟨y, rfl⟩ := ((homFunctor G b).inclusionValue_bijective (a := w)).2 y
    obtain ⟨z, rfl⟩ := (N₂.inclusionValue_bijective (a := w)).2 z
    rw [← homValue_inclusion, ← homValue_inclusion]
    refine ⟨z, ?_, ?_⟩
    · have k := mem_cospanRelation_inclusion r₁ r₂ (mem_cospanRelation.2 ⟨⟨hx, hz⟩, by
        rw [← neg_sub]
        exact neg_mem h⟩)
      rw [← LinearEquiv.symm_apply_apply (homValue F a _) x] at k
      exact k
    · have k := mem_cospanRelation_inclusion r₃ r₄ (mem_cospanRelation.2 ⟨⟨hz, hy⟩, h'⟩)
      rw [← LinearEquiv.symm_apply_apply (homValue G b _) y] at k
      exact k

end TwistedComplexes

end CategoryTheory
