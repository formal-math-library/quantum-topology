import Canon.Lemmas.ComplementaryLemmas.PerfectModule.Basic

/-!
# Modules dominated by a finite complex

Let `f : M → N` be a linear map of `R`-modules.  `ComplementaryLemmas.FactorsBy R n f` says that, up to a
resolution of `M`, the map `f` factors through a complex `Gₙ → ⋯ → G₀` of modules with finite
resolutions by finitely generated projective modules.  If the identity of `M` has this property,
then `M` itself has such a resolution: a retract of a perfect complex is perfect.

As an application, let `A → B` be a homomorphism of algebras over a commutative ring `C`, and `M` a
`B`-module that has a finite resolution over `A`.  If `B` has one over `C`, then so has `M`. 
Nothing is asked of `A` over `C` or of `B` over `A`.
-/

universe u

namespace ComplementaryLemmas

variable (R : Type u) [Ring R]

section Fibre

variable {R} {X L Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup L] [Module R L]
  [AddCommGroup Y] [Module R Y] (θ : X →ₗ[R] Y) (j : L →ₗ[R] Y)

/-- The fibre product of two linear maps `θ : X → Y` and `j : L → Y`. -/
def fibreProduct : Submodule R (X × L) :=
  LinearMap.ker (θ ∘ₗ LinearMap.fst R X L - j ∘ₗ LinearMap.snd R X L)

/-- A pair belongs to the fibre product when its two images agree. -/
theorem mem_fibreProduct {x : X × L} : x ∈ fibreProduct θ j ↔ θ x.1 = j x.2 := by
  simp [fibreProduct, sub_eq_zero]

/-- The fibre product of a surjection of modules with finite resolutions with a map from such a
module has a finite resolution. -/
theorem resolved_fibreProduct (hθ : Function.Surjective θ) (hX : Resolved R X) (hL : Resolved R L)
    (hY : Resolved R Y) : Resolved R (fibreProduct θ j) :=
  Resolved.of_exact_left (fibreProduct θ j).subtype
    (θ ∘ₗ LinearMap.fst R X L - j ∘ₗ LinearMap.snd R X L) (Submodule.subtype_injective _)
    (fun y => (hθ y).imp' (fun x => (x, 0)) fun x hx => by simp [hx])
    (LinearMap.exact_subtype_ker_map _) (Resolved.prod_iff.2 ⟨hX, hL⟩) hY

/-- A map into the fibre product given by maps into both factors. -/
def fibreLift {M : Type u} [AddCommGroup M] [Module R M] (a : M →ₗ[R] X) (b : M →ₗ[R] L)
    (h : θ ∘ₗ a = j ∘ₗ b) : M →ₗ[R] fibreProduct θ j :=
  (a.prod b).codRestrict _ fun m => (mem_fibreProduct θ j).2 (DFunLike.congr_fun h m)

end Fibre

/-- The map `f : M → N` factors, up to a resolution of `M`, through a complex `Gₙ → ⋯ → G₀ → N` of
modules with finite resolutions. -/
def FactorsBy : ℕ → ∀ {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N],
    (M →ₗ[R] N) → Prop
  | 0, M, N, _, _, _, _, f => ∃ (G : Type u) (_ : AddCommGroup G) (_ : Module R G) (φ : M →ₗ[R] G)
      (ε : G →ₗ[R] N), Resolved R G ∧ ε ∘ₗ φ = f
  | n + 1, M, N, _, _, _, _, f => ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P)
      (p : P →ₗ[R] M) (G : Type u) (_ : AddCommGroup G) (_ : Module R G) (φ : P →ₗ[R] G)
      (ε : G →ₗ[R] N) (g : LinearMap.ker p →ₗ[R] LinearMap.ker ε), Function.Surjective p ∧
        Resolved R G ∧ ε ∘ₗ φ = f ∘ₗ p ∧
          (LinearMap.ker ε).subtype ∘ₗ g = φ ∘ₗ (LinearMap.ker p).subtype ∧ FactorsBy n g

namespace FactorsBy

variable {R} {n : ℕ} {M N M' N' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

/-- A map that factors stays so when it is followed by another one. -/
theorem comp_left {f : M →ₗ[R] N} (h : FactorsBy R n f) (g : N →ₗ[R] N') :
    FactorsBy R n (g ∘ₗ f) := by
  induction n generalizing M N N' with
  | zero =>
    obtain ⟨G, _, _, φ, ε, h1, rfl⟩ := h
    exact ⟨G, _, _, φ, g ∘ₗ ε, h1, rfl⟩
  | succ n ih =>
    obtain ⟨P, _, _, p, G, _, _, φ, ε, k, h1, h2, h3, h4, h5⟩ := h
    have hle : LinearMap.ker ε ≤ LinearMap.ker (g ∘ₗ ε) := LinearMap.ker_le_ker_comp ε g
    refine ⟨P, _, _, p, G, _, _, φ, g ∘ₗ ε, Submodule.inclusion hle ∘ₗ k, h1, h2, ?_, ?_,
      ih h5 _⟩
    · rw [LinearMap.comp_assoc, h3, LinearMap.comp_assoc]
    · exact h4

/-- A map that factors stays so when it is preceded by another one. -/
theorem comp_right {f : M →ₗ[R] N} (h : FactorsBy R n f) (g : M' →ₗ[R] M) :
    FactorsBy R n (f ∘ₗ g) := by
  induction n generalizing M N M' with
  | zero =>
    obtain ⟨G, _, _, φ, ε, h1, rfl⟩ := h
    exact ⟨G, _, _, φ ∘ₗ g, ε, h1, rfl⟩
  | succ n ih =>
    obtain ⟨P, _, _, p, G, _, _, φ, ε, k, h1, h2, h3, h4, h5⟩ := h
    have hE := fun x : fibreProduct g p => (mem_fibreProduct g p).1 x.2
    let p' : fibreProduct g p →ₗ[R] M' := LinearMap.fst R M' P ∘ₗ (fibreProduct g p).subtype
    let q : fibreProduct g p →ₗ[R] P := LinearMap.snd R M' P ∘ₗ (fibreProduct g p).subtype
    let r : LinearMap.ker p' →ₗ[R] LinearMap.ker p :=
      (q ∘ₗ (LinearMap.ker p').subtype).codRestrict _ fun x => by
        have hx : x.1.1.1 = 0 := x.2
        exact (hE x.1).symm.trans (by rw [hx, map_zero])
    refine ⟨fibreProduct g p, inferInstance, inferInstance, p', G, _, _, φ ∘ₗ q, ε, k ∘ₗ r,
      fun m => ?_, h2, ?_, ?_, ih (M' := LinearMap.ker p') h5 r⟩
    · obtain ⟨x, hx⟩ := h1 (g m)
      exact ⟨⟨(m, x), (mem_fibreProduct g p).2 hx.symm⟩, rfl⟩
    · refine LinearMap.ext fun x => ?_
      exact (DFunLike.congr_fun h3 (q x)).trans (congrArg f (hE x).symm)
    · exact LinearMap.ext fun x => DFunLike.congr_fun h4 (r x)

/-- Let `f : M → L` factor through a complex, let `θ : X → Y` be a surjection of modules with finite
resolutions and `j : L → Y` a map.  Then every map from `M` to the fibre product of `θ` and `j` over
`f` factors through a complex. -/
theorem fibreLift {X L Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup L] [Module R L]
    [AddCommGroup Y] [Module R Y] {f : M →ₗ[R] L} (h : FactorsBy R n f) (θ : X →ₗ[R] Y)
    (hθ : Function.Surjective θ) (hX : Resolved R X) (hY : Resolved R Y) (j : L →ₗ[R] Y)
    (i : M →ₗ[R] X) (hi : θ ∘ₗ i = j ∘ₗ f) : FactorsBy R n (ComplementaryLemmas.fibreLift θ j i f hi) := by
  cases n with
  | zero =>
    obtain ⟨G, _, _, φ, ε, h1, rfl⟩ := h
    refine ⟨fibreProduct θ (j ∘ₗ ε), inferInstance, inferInstance,
      ComplementaryLemmas.fibreLift θ (j ∘ₗ ε) i φ hi,
      ComplementaryLemmas.fibreLift θ j (LinearMap.fst R X G ∘ₗ Submodule.subtype _)
        (ε ∘ₗ LinearMap.snd R X G ∘ₗ Submodule.subtype _) ?_,
      resolved_fibreProduct θ _ hθ hX h1 hY, rfl⟩
    exact LinearMap.ext fun x => (mem_fibreProduct _ _).1 x.2
  | succ n =>
    obtain ⟨P, _, _, p, G, _, _, φ, ε, k, h1, h2, h3, h4, h5⟩ := h
    have hi' : θ ∘ₗ (i ∘ₗ p) = (j ∘ₗ ε) ∘ₗ φ := by
      rw [← LinearMap.comp_assoc, hi, LinearMap.comp_assoc, LinearMap.comp_assoc, h3]
    have hE := fun x : fibreProduct θ (j ∘ₗ ε) => (mem_fibreProduct θ (j ∘ₗ ε)).1 x.2
    let ε' : fibreProduct θ (j ∘ₗ ε) →ₗ[R] fibreProduct θ j :=
      ComplementaryLemmas.fibreLift θ j (LinearMap.fst R X G ∘ₗ Submodule.subtype _)
        (ε ∘ₗ LinearMap.snd R X G ∘ₗ Submodule.subtype _) (LinearMap.ext hE)
    have h0 : ∀ x : LinearMap.ker ε, ε x = 0 := fun x => x.2
    let r : LinearMap.ker ε →ₗ[R] LinearMap.ker ε' :=
      (ComplementaryLemmas.fibreLift θ (j ∘ₗ ε) 0 (LinearMap.ker ε).subtype
        (LinearMap.ext fun x => by simp [h0 x])).codRestrict _ fun x =>
          Subtype.ext (Prod.ext rfl (h0 x))
    refine ⟨P, _, _, p, fibreProduct θ (j ∘ₗ ε), inferInstance, inferInstance,
      ComplementaryLemmas.fibreLift θ (j ∘ₗ ε) (i ∘ₗ p) φ hi', ε', r ∘ₗ k, h1,
      resolved_fibreProduct θ _ hθ hX h2 hY, ?_, ?_, h5.comp_left (N' := LinearMap.ker ε') r⟩
    · exact LinearMap.ext fun x => Subtype.ext (Prod.ext rfl (DFunLike.congr_fun h3 x))
    · refine LinearMap.ext fun x => Subtype.ext (Prod.ext ?_ (DFunLike.congr_fun h4 x))
      have hx : p x = 0 := x.2
      change (0 : X) = i (p x)
      rw [hx, map_zero]

end FactorsBy

variable {R}

/-- A module with a finite resolution is finitely generated. -/
theorem Resolved.finite {M : Type u} [AddCommGroup M] [Module R M] (h : Resolved R M) :
    Module.Finite R M := by
  obtain ⟨n | n, h⟩ := h
  · exact h.1
  · obtain ⟨P, _, _, f, h1, -, h2, -⟩ := h
    exact Module.Finite.of_surjective f h2

/-- **A retract of a perfect complex is perfect**: if the identity of `M` factors, up to a
resolution of `M`, through a finite complex of modules with finite resolutions, then `M` has a
finite resolution. -/
theorem Resolved.of_factorsBy_id {n : ℕ} {M : Type u} [AddCommGroup M] [Module R M]
    (h : FactorsBy R n (LinearMap.id : M →ₗ[R] M)) : Resolved R M := by
  induction n generalizing M with
  | zero =>
    obtain ⟨G, _, _, φ, ε, h1, h2⟩ := h
    obtain ⟨e⟩ := exists_equiv_ker_prod_of_section ε φ h2
    exact (Resolved.prod_iff.1 (h1.of_equiv e)).2
  | succ n ih =>
    obtain ⟨P, _, _, p, G, _, _, φ, ε, k, h1, h2, h3, h4, h5⟩ := h
    have hp : ∀ x, ε (φ x) = p x := DFunLike.congr_fun h3
    have := h2.finite
    have : Module.Finite R M := Module.Finite.of_surjective ε fun m =>
      (h1 m).imp' φ fun x hx => (hp x).trans hx
    obtain ⟨a, π, hπ⟩ := Module.Finite.exists_fin' R G
    obtain ⟨b, α, hα⟩ := Module.Finite.exists_fin' R M
    obtain ⟨l, hl⟩ := Module.projective_lifting_property p α h1
    obtain ⟨s, hs⟩ := Module.projective_lifting_property α (ε ∘ₗ π) hα
    have hl' : ∀ x, p (l x) = α x := DFunLike.congr_fun hl
    have hs' : ∀ x, α (s x) = ε (π x) := DFunLike.congr_fun hs
    let l' : LinearMap.ker α →ₗ[R] LinearMap.ker p :=
      (l ∘ₗ (LinearMap.ker α).subtype).codRestrict _ fun x => (hl' x).trans x.2
    let θ : (Fin b → R) × (Fin a → R) →ₗ[R] G := (φ ∘ₗ l).coprod π
    have hθ : Function.Surjective θ := fun g => (hπ g).imp' (fun x => (0, x)) fun x hx => by
      simp [θ, hx]
    let i : LinearMap.ker α →ₗ[R] (Fin b → R) × (Fin a → R) :=
      LinearMap.inl R _ _ ∘ₗ (LinearMap.ker α).subtype
    have hi : θ ∘ₗ i = (LinearMap.ker ε).subtype ∘ₗ (k ∘ₗ l') := by
      refine LinearMap.ext fun x => ?_
      have h := DFunLike.congr_fun h4 (l' x)
      refine Eq.trans ?_ h.symm
      change φ (l x) + π 0 = φ (l x)
      rw [map_zero, add_zero]
    let e : fibreProduct θ (LinearMap.ker ε).subtype →ₗ[R] LinearMap.ker α :=
      ((LinearMap.id.coprod s) ∘ₗ LinearMap.fst R _ _ ∘ₗ Submodule.subtype _).codRestrict _
        fun x => by
          have hx := (mem_fibreProduct θ (LinearMap.ker ε).subtype).1 x.2
          have h0 : ε ((LinearMap.ker ε).subtype x.1.2) = 0 := x.1.2.2
          rw [← hx] at h0
          simpa [θ, hp, hl', hs'] using h0
    have h6 := ((h5.comp_right (M' := LinearMap.ker α) l').fibreLift θ hθ
      (.of_projective _) h2 (LinearMap.ker ε).subtype i hi).comp_left (N' := LinearMap.ker α) e
    have h7 : e ∘ₗ ComplementaryLemmas.fibreLift θ (LinearMap.ker ε).subtype i (k ∘ₗ l') hi =
        LinearMap.id := LinearMap.ext fun x => Subtype.ext (by
      change (x : Fin b → R) + s 0 = x
      rw [map_zero, add_zero])
    rw [h7] at h6
    exact Resolved.of_exact_right (LinearMap.ker α).subtype α (Submodule.subtype_injective _) hα
      (LinearMap.exact_subtype_ker_map α) (ih h6) (.of_projective _)

end ComplementaryLemmas
