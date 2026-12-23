import Canon.AlgebraicGeometry.CharacterVariety.Rigid
import Canon.Topology.Sheaves.LocalSystem.Sanity
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Data.Int.Order.Units

universe u

open CategoryTheory Topology

noncomputable section

namespace AlgebraicGeometry.Space

/-- `T_γ` carries the loop `γ_* ℓ` at `y` to the value of `ρ` on `ℓ`: `T_γ(ρ)(γ⁻¹ ℓ γ) = ρ(ℓ)`.
Catches transport along a wrong path (for example `γ` followed by some other loop).
Catalogue: rt-con-path-isomorphism-between-betti-representation-varieties-diff. -/
theorem bettiPathIso_apply_map (X : Over (Spec (.of ℂ))) {x y : ComplexPoints X} (γ : Path x y)
    (G : CommAlgCat.{0} (CommRingCat.of ℂ) ⥤ GrpCat.{0}) (A : CommAlgCat.{0} (CommRingCat.of ℂ))
    (ρ : FundamentalGroup (ComplexPoints X) x →* G.obj A)
    (ℓ : FundamentalGroup (ComplexPoints X) x) :
    (show FundamentalGroup (ComplexPoints X) y →* G.obj A from (bettiPathIso X γ G).hom.app A ρ)
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ ℓ) = ρ ℓ :=
  congrArg (ρ : FundamentalGroup (ComplexPoints X) x →* G.obj A)
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm_apply_apply ℓ)

/-- `T_γ` is `G`-equivariant for the conjugation actions, so it descends to the Betti moduli
spaces. Catches a transport that also moves the values of `ρ`.
Catalogue: rt-con-path-isomorphism-between-betti-representation-varieties-diff. -/
theorem bettiPathIso_conj (X : Over (Spec (.of ℂ))) {x y : ComplexPoints X} (γ : Path x y)
    (G : CommAlgCat.{0} (CommRingCat.of ℂ) ⥤ GrpCat.{0}) (A : CommAlgCat.{0} (CommRingCat.of ℂ))
    (g : G.obj A) (ρ : (bettiRepresentationSpace X x G).obj A) :
    (bettiPathIso X γ G).hom.app A ((conjAction _ G).smul A g ρ) =
      (conjAction _ G).smul A g ((bettiPathIso X γ G).hom.app A ρ) :=
  MonoidHom.ext fun _ => rfl

variable {k : CommRingCat.{u}} {Γ : Type u} [Group Γ] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- (Degenerate) With `Q` trivial every `G`-local system has a twisted structure: the untwisted
character prestack is recovered.
Catalogue: rt-def-loc-g-l-twisted-character-stack-unoriented-surface. -/
theorem TwistedCharacterStack.exists_of_trivial
    (π : G ⟶ (Functor.const _).obj (GrpCat.of PUnit.{u + 1})) (w : Γ →* PUnit.{u + 1})
    (ρ₀ : CharacterStack Γ G) :
    ∃ ρ : TwistedCharacterStack Γ π w, ρ.toCharacterStack = ρ₀ :=
  ⟨⟨ρ₀, 1, fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _⟩, rfl⟩

variable {𝒬 : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- The induced `𝒬`-local system of a twisted object is isomorphic to `w`: `π(ρ γ) = 1` iff
`w γ = 1` over the test algebra. Catches a carrier that forgets the identification with the
orientation cover.
Catalogue: rt-def-loc-g-l-twisted-character-stack-unoriented-surface. -/
theorem TwistedCharacterStack.pi_eq_one_iff {π : G ⟶ 𝒬} {w : Γ →* 𝒬.obj (CommAlgCat.of k k)}
    (ρ : TwistedCharacterStack Γ π w) (γ : Γ) :
    π.app ρ.toCharacterStack.base (ρ.toCharacterStack.rep γ) = 1 ↔
      𝒬.map (CommAlgCat.ofHom (Algebra.ofId k ρ.toCharacterStack.base)) (w γ) = 1 := by
  rw [← ρ.iso_spec γ]
  constructor
  · intro h
    have := congrArg (fun q => ρ.iso * q * ρ.iso⁻¹) h
    simpa [mul_assoc] using this
  · intro h
    simp [h]

/-- A morphism between twisted objects that carries one identification `z` to the other has its
conjugating element in the kernel `G^∨` of `π`. Catches morphisms not required to respect the
identifications. Catalogue: rt-def-loc-g-l-twisted-character-stack-unoriented-surface. -/
theorem TwistedCharacterStack.pi_conj_eq_one {π : G ⟶ 𝒬} {w : Γ →* 𝒬.obj (CommAlgCat.of k k)}
    {ρ σ : TwistedCharacterStack Γ π w} (m : ρ ⟶ σ)
    (h : 𝒬.map (CharacterStack.Hom.base m.1) ρ.iso = σ.iso) :
    π.app σ.toCharacterStack.base (CharacterStack.Hom.conj m.1) = 1 := by
  rw [← m.2, h, inv_mul_cancel]

/-- (Degenerate) `ℝP²`, `Γ = π₁ = ℤ/2`, `w = id` its orientation character, `G^L = Q = ℤ/2`
(`G^∨ = 1`): the tautological representation `ρ = id` with `z = 1` is an object. Catches an
identification condition that no representation with `π ∘ ρ = w` satisfies (wrong side of `z`).
Catalogue: rt-def-loc-g-l-twisted-character-stack-unoriented-surface. -/
noncomputable def twistedRP2 : TwistedCharacterStack.{0} (k := CommRingCat.of ℂ)
    (Multiplicative (ZMod 2)) (𝟙 ((Functor.const _).obj (GrpCat.of (Multiplicative (ZMod 2)))))
    (MonoidHom.id _) :=
  ⟨⟨CommAlgCat.of ℂ ℂ, MonoidHom.id _⟩, 1, fun γ => by simp⟩

end AlgebraicGeometry.Space

namespace TopCat

open TopologicalSpace in
/-- The constant sheaf `ℂ` is an object of `Loc(T)`. Catches a local-constancy or finiteness
condition that the trivial local system fails.
Catalogue: rt-def-loc-local-systems-torus-loc-qc. -/
theorem TorusLocalSystems.exists_constantSheaf (n : ℕ) :
    ∃ L : TorusLocalSystems n, L.obj = (constantSheaf (Opens.grothendieckTopology _)
      (ModuleCat.{0} ℂ)).obj (ModuleCat.of ℂ ℂ) := by
  obtain ⟨E, hE⟩ := LocallyConstantSheaf.exists_constantSheaf (k := ℂ)
    (TopCat.of (Fin n → ℂˣ)) (ModuleCat.of ℂ ℂ)
  exact ⟨⟨E.sheaf, E.isLocallyConstant⟩, hE⟩

/-- (Exclusion) For `n ≥ 1` the skyscraper `ℂ` at `1 ∈ T` is not a local system on `T`: `T` has
no isolated points. Catches `Loc(T)` taken to be all sheaves, or a discrete torus.
Catalogue: rt-def-loc-local-systems-torus-loc-qc. -/
theorem TorusLocalSystems.not_exists_skyscraper (n : ℕ)
    [∀ U : TopologicalSpace.Opens (TopCat.of (Fin (n + 1) → ℂˣ)),
      Decidable ((1 : Fin (n + 1) → ℂˣ) ∈ U)] :
    ¬ ∃ L : TorusLocalSystems (n + 1),
      L.obj = skyscraperSheaf (X := TopCat.of (Fin (n + 1) → ℂˣ)) 1 (ModuleCat.of ℂ ℂ) := by
  rintro ⟨L, hL⟩
  have hp : ¬ IsOpen ({1} : Set (Fin (n + 1) → ℂˣ)) := by
    intro h
    have h0 := (isOpenMap_eval (0 : Fin (n + 1))) _ h
    rw [Set.image_singleton] at h0
    have h1 := Units.isOpenEmbedding_val.isOpenMap _ h0
    rw [Set.image_singleton] at h1
    exact not_isOpen_singleton _ h1
  exact Sheaf.not_isLocallyConstant_skyscraper (X := TopCat.of (Fin (n + 1) → ℂˣ)) _ hp
    (ModuleCat.of ℂ ℂ) (hL ▸ L.property)

end TopCat

namespace groupCohomology

variable {𝔊 A : Type*} [Group 𝔊] [Group A]

/-- (Agreement) For the trivial action a 1-cocycle is exactly a homomorphism `𝔊 → A`. Catches
the opposite order `c(gh) = g(c(h)) c(g)` (an anti-homomorphism for the trivial action).
Catalogue: rt-con-first-nonabelian-cohomology-set-1. -/
theorem isNonabelianCocycle_one_iff (c : 𝔊 → A) :
    IsNonabelianCocycle (1 : 𝔊 →* MulAut A) c ↔ ∃ f : 𝔊 →* A, ⇑f = c := by
  constructor
  · intro h
    exact ⟨MonoidHom.mk' c fun g g' => by simpa using h g g', rfl⟩
  · rintro ⟨f, rfl⟩ g g'
    simp

/-- Coboundaries `g ↦ a⁻¹ g(a)` are 1-cocycles with trivial class. Catches a relation or a
cocycle condition that ignores the action. Catalogue: rt-con-first-nonabelian-cohomology-set-1. -/
theorem NonabelianH1.coboundary_eq_one (σ : 𝔊 →* MulAut A) (a : A) :
    (Quot.mk _ ⟨fun g => a⁻¹ * σ g a, fun g h => by simp [mul_assoc]⟩ : NonabelianH1 σ) =
      Quot.mk _ ⟨fun _ => 1, fun g h => by simp⟩ :=
  (Quot.sound ⟨a, fun g => by simp⟩).symm

/-- With trivial action on a commutative `A`, distinct homomorphisms give distinct classes.
Catches a relation identifying too much. Catalogue: rt-con-first-nonabelian-cohomology-set-1. -/
theorem NonabelianH1.mk_injective_of_comm {B : Type*} [CommGroup B]
    (c c' : {c : 𝔊 → B // IsNonabelianCocycle (1 : 𝔊 →* MulAut B) c})
    (h : (Quot.mk _ c : NonabelianH1 (1 : 𝔊 →* MulAut B)) = Quot.mk _ c') : c = c' := by
  have := Quot.eqvGen_exact h
  clear h
  induction this with
  | rel x y hxy =>
    obtain ⟨a, ha⟩ := hxy
    exact Subtype.ext (funext fun g => by
      rw [ha g]; simp [mul_comm a⁻¹, mul_assoc])
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end groupCohomology

namespace FundamentalGroup

/-- (Degenerate) `H¹(X, GL(0, ℂ))` is a point. Catches an off-by-one rank.
Catalogue: rt-def-first-nonabelian-cohomology-set-h. -/
theorem NonabelianH1.subsingleton_zero (X : Type*) [TopologicalSpace X] (x : X) :
    Subsingleton (NonabelianH1 X x 0) := by
  have hGL : ∀ u v : Matrix.GeneralLinearGroup (Fin 0) ℂ, u = v :=
    fun u v => Units.ext (Subsingleton.elim _ _)
  constructor
  rintro ⟨c⟩ ⟨c'⟩
  exact congrArg _ (Subtype.ext (funext fun _ => hGL _ _))

/-- Conjugate representations `ρ` and `a⁻¹ ρ a` define the same class of `H¹(X, GL(n, ℂ))`.
Catches a quotient without conjugation (`Hom` instead of `Hom / GLₙ`).
Catalogue: rt-def-first-nonabelian-cohomology-set-h. -/
theorem NonabelianH1.mk_conj (X : Type*) [TopologicalSpace X] (x : X) (n : ℕ)
    (ρ : FundamentalGroup X x →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (a : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    (Quot.mk _ ⟨ρ, fun g h => by rw [map_mul]; rfl⟩ : NonabelianH1 X x n) =
      Quot.mk _ ⟨fun g => a⁻¹ * ρ g * a, fun g h => by
        simp only [map_mul, mul_assoc, MonoidHom.one_apply, MulAut.one_apply,
          mul_inv_cancel_left]⟩ :=
  Quot.sound ⟨a, fun _ => rfl⟩

end FundamentalGroup

namespace groupCohomology

variable {𝔊 E G : Type*} [Group 𝔊] [Group E] [Group G] (σE : 𝔊 →* MulAut E)
  (σG : 𝔊 →* MulAut G) (p : E →* G) (hp : ∀ g e, p (σE g e) = σG g (p e))

/-- (Exactness) A point `x = p(e)` with `e` fixed has trivial coboundary. Catches a coboundary
that does not vanish on `p(E^𝔊)` (a class not computed from the lift `x̃`).
Catalogue: rt-con-coboundary-morphism-g-h-1-s. -/
theorem coboundary_eq_one_of_lift (hsurj : Function.Surjective p)
    (x : {x : G // ∀ g, σG g x = x}) (e : E) (he : ∀ g, σE g e = e) (hx : x.1 = p e) :
    coboundary σE σG p hp hsurj x = Quot.mk _ ⟨fun _ => 1, fun g h => by simp⟩ := by
  refine Quot.sound ⟨⟨(hsurj x).choose⁻¹ * e, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, (hsurj x).choose_spec, hx, inv_mul_cancel]⟩,
    fun g => Subtype.ext ?_⟩
  simp [mul_assoc, he]

/-- Sign action of `ℤˣ` on `Multiplicative ℤ`. -/
def signAction : ℤˣ →* MulAut (Multiplicative ℤ) where
  toFun u :=
    { toFun := fun m => .ofAdd ((u : ℤ) * m.toAdd)
      invFun := fun m => .ofAdd ((u : ℤ) * m.toAdd)
      left_inv := fun m => by simp [← mul_assoc, ← Units.val_mul, Int.units_mul_self]
      right_inv := fun m => by simp [← mul_assoc, ← Units.val_mul, Int.units_mul_self]
      map_mul' := fun a b => by simp [mul_add] }
  map_one' := MulEquiv.ext fun m => by simp
  map_mul' u v := MulEquiv.ext fun m => by simp [mul_assoc]

/-- Reduction `ℤ → ℤ/2`, multiplicatively. -/
def modTwo : Multiplicative ℤ →* Multiplicative (ZMod 2) :=
  (Int.castAddHom (ZMod 2)).toMultiplicative

/-- Reduction mod 2 is equivariant (the sign acts trivially on `ℤ/2`). -/
theorem modTwo_equivariant (g : ℤˣ) (e : Multiplicative ℤ) :
    modTwo (signAction g e) = (1 : ℤˣ →* MulAut (Multiplicative (ZMod 2))) g (modTwo e) := by
  rcases Int.units_eq_one_or g with rfl | rfl <;>
    simp [modTwo, signAction, ZMod.neg_eq_self_mod_two]

/-- Reduction mod 2 is surjective. -/
theorem modTwo_surjective : Function.Surjective modTwo := fun x => by
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective x.toAdd
  exact ⟨.ofAdd z, by simp [modTwo, hz]⟩

/-- For `ℤˣ` acting on `0 → 2ℤ → ℤ → ℤ/2 → 0` by sign, the coboundary of
`1 ∈ ℤ/2` is nontrivial in `H¹(ℤˣ, 2ℤ) = ℤ/2`. Catches a constant (trivial) coboundary.
Catalogue: rt-con-canonical-homomorphism-g-1, rt-con-coboundary-morphism-g-h-1-s,
rt-con-coboundary-morphism-induced-z-structure-central-extensions-g. -/
theorem coboundary_signAction_ne_one :
    coboundary signAction 1 modTwo modTwo_equivariant modTwo_surjective
      ⟨.ofAdd 1, fun _ => rfl⟩ ≠ Quot.mk _ ⟨fun _ => 1, fun g h => by simp⟩ := by
  let f : {c : ℤˣ → modTwo.ker // IsNonabelianCocycle
      (kerAction signAction 1 modTwo modTwo_equivariant) c} → ZMod 4 :=
    fun c => (((c.1 (-1) : Multiplicative ℤ).toAdd : ℤ) : ZMod 4)
  have hf : ∀ c c' : {c : ℤˣ → modTwo.ker // IsNonabelianCocycle
      (kerAction signAction 1 modTwo modTwo_equivariant) c},
      (∃ a : modTwo.ker, ∀ g, c'.1 g = a⁻¹ * c.1 g *
        kerAction signAction 1 modTwo modTwo_equivariant g a) → f c = f c' := by
    rintro c c' ⟨a, ha⟩
    obtain ⟨b, hb⟩ : (2 : ℤ) ∣ (a : Multiplicative ℤ).toAdd :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (by
        have := a.2; rw [MonoidHom.mem_ker] at this
        simpa [modTwo] using congrArg Multiplicative.toAdd this)
    simp only [f, ha (-1), Subgroup.coe_mul, Subgroup.coe_inv, kerAction_apply_coe]
    simp [signAction, hb]
    ring_nf
    have : ((4 : ℤ) : ZMod 4) = 0 := rfl
    simp [show (4 : ZMod 4) = 0 from rfl]
  have key : ∀ e : Multiplicative ℤ, modTwo e = .ofAdd 1 →
      (((e⁻¹ * signAction (-1) e).toAdd : ℤ) : ZMod 4) ≠ (((1 : Multiplicative ℤ).toAdd : ℤ) :
        ZMod 4) := by
    intro e he
    have hc : ((e.toAdd : ℤ) : ZMod 2) = 1 := congrArg Multiplicative.toAdd he
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (e.toAdd - 1) 2).1 (by
      rw [Int.cast_sub, hc, Int.cast_one, sub_self])
    have he' : e.toAdd = 2 * m + 1 := by omega
    have h2 : (e⁻¹ * signAction (-1) e).toAdd = 4 * (-m - 1) + 2 := by
      simp [signAction, he']
      ring
    rw [h2]
    simp [show (4 : ZMod 4) = 0 from rfl]
    decide
  intro h
  exact key _ (modTwo_surjective _).choose_spec (congrArg (Quot.lift f hf) h)

end groupCohomology

namespace MonoidHom

/-- (Degenerate) Every representation of a trivial group is rigid: `Hom(1, G)` is a point.
Catches a rigidity notion demanding more than the orbit (for example a discrete `G`).
Catalogue: rt-def-rigid-representation. -/
theorem isRigidRep_of_subsingleton {Γ G : Type*} [Group Γ] [Subsingleton Γ] [Group G]
    [TopologicalSpace G] (ρ : Γ →* G) : ρ.IsRigidRep := by
  unfold IsRigidRep
  exact Filter.mem_of_superset Filter.univ_mem fun σ _ =>
    ⟨1, fun γ => by rw [Subsingleton.elim γ 1]; simp⟩

/-- (Exclusion) The trivial representation of `ℤ` in `ℝ` (multiplicatively) is not rigid: nearby
representations `n ↦ n t` are not conjugate to it. Catches an orbit required to be closed (or
anything true of every representation into an abelian group).
Catalogue: rt-def-rigid-representation. -/
theorem not_isRigidRep_one : ¬ (1 : Multiplicative ℤ →* Multiplicative ℝ).IsRigidRep := by
  intro h
  unfold IsRigidRep at h
  let _ : TopologicalSpace (Multiplicative ℤ →* Multiplicative ℝ) :=
    .induced DFunLike.coe inferInstance
  let f : ℝ → (Multiplicative ℤ →* Multiplicative ℝ) := fun t => zpowersHom _ (.ofAdd t)
  have hf : Continuous f := continuous_induced_rng.2 (continuous_pi fun m => by
    simp only [f, Function.comp_apply, zpowersHom_apply, ← ofAdd_zsmul]
    exact continuous_ofAdd.comp (continuous_const_smul _))
  have h0 : f 0 = 1 := MonoidHom.ext fun m => by simp [f]
  have hpre := hf.continuousAt.preimage_mem_nhds (x := 0) (by rw [h0]; exact h)
  have hsub : f ⁻¹' {σ | ∃ g : Multiplicative ℝ, ∀ γ, σ γ = g * (1 : Multiplicative ℤ →* _) γ * g⁻¹}
      ⊆ {0} := fun t ⟨g, hg⟩ => by
    have := hg (.ofAdd 1)
    simpa [f] using this
  have h1 : ({0} : Set ℝ) ∈ 𝓝[≠] (0 : ℝ) := nhdsWithin_le_nhds (Filter.mem_of_superset hpre hsub)
  have h2 : ({0}ᶜ : Set ℝ) ∈ 𝓝[≠] (0 : ℝ) := self_mem_nhdsWithin
  exact (Filter.NeBot.ne (inferInstance : (𝓝[≠] (0 : ℝ)).NeBot)) (Filter.empty_mem_iff_bot.1
    (by simpa using Filter.inter_mem h1 h2))

/-- (Degenerate) Every representation into `GL₀(ℂ)` is properly rigid (the zero representation is
semisimple, and `Hom(Γ, GL₀)` is a point). Catches ⸢reductive⸣ read as ⸢irreducible⸣.
Catalogue: rt-def-properly-rigid-representation. -/
theorem isProperlyRigid_zero {Γ : Type*} [Group Γ]
    (ρ : Γ →* Matrix.GeneralLinearGroup (Fin 0) ℂ) : ρ.IsProperlyRigid := by
  have hGL : ∀ u v : Matrix.GeneralLinearGroup (Fin 0) ℂ, u = v :=
    fun u v => Units.ext (Subsingleton.elim _ _)
  unfold IsProperlyRigid
  dsimp only
  let _ : TopologicalSpace (Γ →* Matrix.GeneralLinearGroup (Fin 0) ℂ) :=
    .induced DFunLike.coe inferInstance
  refine ⟨(isSemisimpleModule_iff _ _).2 ⟨fun N => ⟨⊤, ?_⟩⟩,
    Filter.mem_of_superset self_mem_nhdsWithin fun σ _ => ⟨1, ?_, fun γ => hGL _ _⟩⟩
  · have hN : N = ⊥ := eq_bot_iff.2 fun v _ =>
      (Submodule.mem_bot _).2 (Subsingleton.elim (α := Fin 0 → ℂ) v 0)
    exact hN ▸ isCompl_bot_top
  · exact fun φ _ hφ => hφ _ ⟨1, by simp⟩

/-- The trivial representation into `GLₙ(ℂ)`, when reductive, is properly rigid: the Zariski
closure of its image is `{1}`, and every representation into `{1}` is trivial. (For `Γ = ℤ`,
`n = 1` it is not rigid in `GL₁`.) Catches the closure taken in the wrong place (all of `GLₙ`).
Catalogue: rt-def-properly-rigid-representation. -/
theorem isProperlyRigid_one {Γ : Type*} [Group Γ] {n : ℕ}
    (h : IsSemisimpleModule (MonoidAlgebra ℂ Γ) (Representation.asModule
      ((Matrix.toLinAlgEquiv'.toRingEquiv.toMonoidHom).comp
        ((Units.coeHom _).comp (1 : Γ →* Matrix.GeneralLinearGroup (Fin n) ℂ))))) :
    (1 : Γ →* Matrix.GeneralLinearGroup (Fin n) ℂ).IsProperlyRigid := by
  have key : ∀ g : Matrix.GeneralLinearGroup (Fin n) ℂ,
      Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℂ) ∈ Module.End.zariskiClosure (Set.range
        fun γ => Matrix.toLin' ((1 : Γ →* Matrix.GeneralLinearGroup (Fin n) ℂ) γ :
          Matrix (Fin n) (Fin n) ℂ)) → g = 1 := by
    intro g hg
    ext i j
    let ℓ : Module.Dual ℂ (Module.End ℂ (Fin n → ℂ)) :=
      (LinearMap.proj i).comp (LinearMap.applyₗ (Pi.single j 1))
    have := hg ((ℓ : Module.End ℂ (Fin n → ℂ) → ℂ) -
        algebraMap ℂ _ (ℓ (Matrix.toLin' (1 : Matrix (Fin n) (Fin n) ℂ))))
      (Subalgebra.sub_mem _ (Algebra.subset_adjoin ⟨ℓ, rfl⟩) (Subalgebra.algebraMap_mem _ _))
      (by rintro _ ⟨γ, rfl⟩; simp [Pi.algebraMap_apply])
    simpa [ℓ, Pi.algebraMap_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one, sub_eq_zero,
      Pi.single_apply, Matrix.one_apply, ite_apply, Pi.one_apply, Pi.zero_apply] using this
  unfold IsProperlyRigid
  dsimp only
  let _ : TopologicalSpace (Γ →* Matrix.GeneralLinearGroup (Fin n) ℂ) :=
    .induced DFunLike.coe inferInstance
  refine ⟨h, Filter.mem_of_superset self_mem_nhdsWithin fun σ hσ =>
    ⟨1, fun φ _ hφ => hφ _ ⟨1, rfl⟩, fun γ => ?_⟩⟩
  rw [key _ (hσ γ)]
  simp

/-- The unipotent Jordan block `ℤ → GL₂(ℂ)`, `n ↦ [[1, n], [0, 1]]`. -/
noncomputable def jordanBlock : Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℂ where
  toFun n := ⟨!![1, (n.toAdd : ℂ); 0, 1], !![1, -(n.toAdd : ℂ); 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  map_one' := Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  map_mul' a b := Units.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm])

/-- (Exclusion) The unipotent Jordan block `ℤ → GL₂(ℂ)`, `1 ↦ [[1, 1], [0, 1]]`, is not properly
rigid: it is not reductive, since the invariant line `ℂ e₁` has no invariant complement. Catches
`IsProperlyRigid` true of every representation, or reductivity dropped.
Catalogue: rt-def-properly-rigid-representation. -/
theorem not_isProperlyRigid_jordanBlock : ¬ jordanBlock.IsProperlyRigid := by
  rintro ⟨hss, -⟩
  set ρ : Representation ℂ (Multiplicative ℤ) (Fin 2 → ℂ) :=
    (Matrix.toLinAlgEquiv'.toRingEquiv.toMonoidHom).comp
    ((Units.coeHom _).comp jordanBlock) with hρ
  have hρ1 : ∀ g (x : Fin 2 → ℂ), ρ g x 1 = x 1 := fun g x => by
    simp [hρ, jordanBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hρ0 : ∀ x : Fin 2 → ℂ, ρ (.ofAdd 1) x 0 = x 0 + x 1 := fun x => by
    simp [hρ, jordanBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  let L : Submodule (MonoidAlgebra ℂ (Multiplicative ℤ)) ρ.asModule :=
    { carrier := {x | ρ.asModuleEquiv x 1 = 0}
      add_mem' := fun {x y} hx hy => by simp_all
      zero_mem' := by simp
      smul_mem' := fun r x hx => by
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add f g hf hg => simp_all [add_smul]
        | single g c =>
          change ρ.asModuleEquiv x 1 = 0 at hx
          change ρ.asModuleEquiv (MonoidAlgebra.single g c • x) 1 = 0
          rw [Representation.single_smul]
          change c * ρ g (ρ.asModuleEquiv x) 1 = 0
          rw [hρ1, hx, mul_zero] }
  obtain ⟨N, hN⟩ := exists_isCompl L
  obtain ⟨a, ha, v, hv, hav⟩ := Submodule.mem_sup.1
    (hN.sup_eq_top ▸ Submodule.mem_top (x := ρ.asModuleEquiv.symm (Pi.single 1 1)))
  have hw : MonoidAlgebra.of ℂ (Multiplicative ℤ) (.ofAdd 1) • v - v ∈ L ⊓ N := by
    refine ⟨?_, N.sub_mem (N.smul_mem _ hv) hv⟩
    show ρ.asModuleEquiv _ 1 = 0
    rw [map_sub, Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of,
      Pi.sub_apply, hρ1, sub_self]
  rw [hN.inf_eq_bot, Submodule.mem_bot] at hw
  have h0 := congrArg (fun x => ρ.asModuleEquiv x 0) hw
  simp only [map_sub, Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of,
    map_zero, Pi.sub_apply, Pi.zero_apply, hρ0, add_sub_cancel_left] at h0
  have h1 := congrArg (fun x => ρ.asModuleEquiv x 1) hav
  have ha1 : ρ.asModuleEquiv a 1 = 0 := ha
  simp [ha1, h0] at h1

end MonoidHom
