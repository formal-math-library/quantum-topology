/-
The torsion of a contraction of finite based complexes.
-/
import Canon.Lemmas.LinearAlgebra.SquareDeterminant

/-!
# The torsion of a contraction

A finite complex is folded to its part of even and its part of odd degree, so that it has maps
`d₀ : C₀ → C₁` and `d₁ : C₁ → C₀`; the degree is remembered by increasing filtrations, the
`q`th step being the part of degree below `q`.  A special contraction of `C` onto a complex `S`
makes the cone of the projection acyclic, with differential `(x, y) ↦ (d x, p x - δ y)` and
homotopy `(x, y) ↦ (h x + i y, 0)`.  The torsion of the contraction is, up to sign, the
determinant of the sum of the two from the odd to the even part of the cone; it is kept as a
square, which needs no ordering of the bases.

* `LinearMap.sqTorsion_eq_of_homotopies`: the torsion of an acyclic complex does not depend on the
  contraction.
* `LinearMap.IsContractionPart.sqTorsion_eq_of_projHomotopy`: the torsion of a contraction
  depends only on the homotopy class of its projection; with zero differential on the small
  complex, only on the projection of cocycles (`sqTorsion_eq_of_cocycles`).
* `LinearMap.IsContractionPart.sqTorsion_comp`: the torsion of a composite is the product.
* `LinearMap.sqTorsion_glue`: the torsion of a glued contraction is the product, which is
  Milnor's multiplicativity for a short exact sequence of based complexes.
-/

open Module

namespace LinearMap

section Filtration

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- An increasing filtration which starts at zero and is eventually everything, as by the parts
of degree below `q` of a bounded graded module. -/
structure IsDegreeFiltration (F : ℕ → Submodule R M) : Prop where
  /-- The filtration increases. -/
  mono : Monotone F
  /-- Nothing has degree below zero. -/
  bot : F 0 = ⊥
  /-- The degrees are bounded. -/
  top : ∃ n, F n = ⊤

/-- A map which raises the degree by one. -/
def RaisesDegree (F : ℕ → Submodule R M) (G : ℕ → Submodule R N) (f : M →ₗ[R] N) : Prop :=
  ∀ q, ∀ x ∈ F q, f x ∈ G (q + 1)

/-- A map which lowers the degree by one. -/
def LowersDegree (F : ℕ → Submodule R M) (G : ℕ → Submodule R N) (f : M →ₗ[R] N) : Prop :=
  ∀ q, ∀ x ∈ F (q + 1), f x ∈ G q

/-- A map which keeps the degree. -/
def KeepsDegree (F : ℕ → Submodule R M) (G : ℕ → Submodule R N) (f : M →ₗ[R] N) : Prop :=
  ∀ q, ∀ x ∈ F q, f x ∈ G q

end Filtration

section Acyclic

variable {R : Type*} [CommRing R] {E O : Type*} [AddCommGroup E] [Module R E] [AddCommGroup O]
  [Module R O] {d₀ : E →ₗ[R] O} {d₁ : O →ₗ[R] E} {k₀ k₀' : E →ₗ[R] O} {k₁ k₁' : O →ₗ[R] E}
  {FE : ℕ → Submodule R E} {FO : ℕ → Submodule R O}

/-- For two contractions of an acyclic complex, the composite of the sum of the differential and
the one with the sum of the differential and the other is `1` plus a nilpotent map. -/
theorem exists_comp_eq_one_add (hE : IsDegreeFiltration FE) (hO : IsDegreeFiltration FO)
    (hd₀ : RaisesDegree FE FO d₀) (hk₀ : LowersDegree FE FO k₀)
    (hk₁ : LowersDegree FO FE k₁) (hk₁' : LowersDegree FO FE k₁')
    (hdd : ∀ x, d₁ (d₀ x) = 0) (he : ∀ x, d₁ (k₀ x) + k₁ (d₀ x) = x)
    (ho : ∀ x, d₀ (k₁ x) + k₀ (d₁ x) = x) (ho' : ∀ x, d₀ (k₁' x) + k₀' (d₁ x) = x) :
    ∃ T : Module.End R E, IsNilpotent T ∧ (d₁ + k₁') ∘ₗ (d₀ + k₀) = 1 + T := by
  set L := (k₁' - k₁) ∘ₗ d₀ with hL
  set K := k₁' ∘ₗ k₀ with hK
  refine ⟨L + K, ?_, ?_⟩
  · have hLL : ∀ x, L (L x) = 0 := fun x => by
      have h₁ := ho (d₀ x)
      have h₂ := ho' (d₀ x)
      rw [hdd, map_zero, add_zero] at h₁ h₂
      simp [hL, h₁, h₂]
    have hLF : ∀ q, ∀ x ∈ FE q, L x ∈ FE q := fun q x hx =>
      sub_mem (hk₁' q _ (hd₀ q x hx)) (hk₁ q _ (hd₀ q x hx))
    have hKF : ∀ q, ∀ x ∈ FE (q + 1), K x ∈ FE q := fun q x hx => by
      have h0 := hk₀ q x hx
      cases q with
      | zero =>
        rw [hO.bot, Submodule.mem_bot] at h0
        simp [hK, h0]
      | succ r => exact hE.mono (Nat.le_succ r) (hk₁' r _ h0)
    obtain ⟨n, hn⟩ := hE.top
    have hTT : ∀ q, ∀ x ∈ FE q, ((L + K) ^ (2 * q)) x = 0 := by
      intro q
      induction q with
      | zero =>
        intro x hx
        rw [hE.bot, Submodule.mem_bot] at hx
        simp [hx]
      | succ q ih =>
        intro x hx
        rw [Nat.mul_succ, pow_add, pow_two, Module.End.mul_apply, Module.End.mul_apply]
        refine ih _ ?_
        have hKx := hKF q x hx
        rw [add_apply, add_apply, map_add, hLL, zero_add, map_add K]
        exact add_mem (hLF q _ hKx) (add_mem (hKF q _ (hLF _ x hx))
          (hKF q _ (hE.mono (Nat.le_succ q) hKx)))
    exact ⟨2 * n, LinearMap.ext fun x => hTT n x (hn ▸ Submodule.mem_top)⟩
  · ext x
    simp [hL, hK, hdd, eq_sub_of_add_eq (he x)]
    abel

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Independence of the contraction.**  For a based acyclic complex, the squared determinant of
the sum of the differential and a contraction does not depend on the contraction. -/
theorem sqTorsion_eq_of_homotopies [IsDomain R] (bE : Basis ι R E) (bO : Basis κ R O)
    (hE : IsDegreeFiltration FE) (hO : IsDegreeFiltration FO)
    (hd₀ : RaisesDegree FE FO d₀) (hd₁ : RaisesDegree FO FE d₁) (hk₀ : LowersDegree FE FO k₀)
    (hk₁ : LowersDegree FO FE k₁) (hk₁' : LowersDegree FO FE k₁')
    (hdd : ∀ x, d₁ (d₀ x) = 0) (hdd' : ∀ x, d₀ (d₁ x) = 0)
    (he : ∀ x, d₁ (k₀ x) + k₁ (d₀ x) = x) (ho : ∀ x, d₀ (k₁ x) + k₀ (d₁ x) = x)
    (ho' : ∀ x, d₀ (k₁' x) + k₀' (d₁ x) = x) :
    sqDet bO bE (d₁ + k₁') = sqDet bO bE (d₁ + k₁) := by
  obtain ⟨T, hT, hPQ'⟩ := exists_comp_eq_one_add hE hO hd₀ hk₀ hk₁ hk₁' hdd he ho ho'
  obtain ⟨S, hS, hPQ⟩ := exists_comp_eq_one_add hE hO hd₀ hk₀ hk₁ hk₁ hdd he ho ho
  obtain ⟨U, hU, hQP⟩ := exists_comp_eq_one_add hO hE hd₁ hk₁ hk₀ hk₀ hdd' ho he he
  have hbij : Function.Bijective (d₀ + k₀) := by
    have h₁ : Function.Bijective ((d₁ + k₁) ∘ₗ (d₀ + k₀)) := by
      rw [hPQ]; exact (Module.End.isUnit_iff _).1 hS.isUnit_one_add
    have h₂ : Function.Bijective ((d₀ + k₀) ∘ₗ (d₁ + k₁)) := by
      rw [hQP]; exact (Module.End.isUnit_iff _).1 hU.isUnit_one_add
    rw [coe_comp] at h₁ h₂
    exact ⟨Function.Injective.of_comp h₁.1, Function.Surjective.of_comp h₂.2⟩
  obtain ⟨e⟩ := nonempty_index_equiv bE bO (LinearEquiv.ofBijective _ hbij)
  have h₁ := sqDet_mul_sqDet bE bO e (d₀ + k₀) (d₁ + k₁')
    (by rw [hPQ']; exact det_one_add_of_isNilpotent hT bE)
  have h₂ := sqDet_mul_sqDet bE bO e (d₀ + k₀) (d₁ + k₁)
    (by rw [hPQ]; exact det_one_add_of_isNilpotent hS bE)
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h₁) (h₁.trans h₂.symm)

end Acyclic

section Cone

variable {R : Type*} [CommRing R]
  {C₀ C₁ S₀ S₁ T₀ T₁ : Type*} [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
  [AddCommGroup S₀] [Module R S₀] [AddCommGroup S₁] [Module R S₁]
  [AddCommGroup T₀] [Module R T₀] [AddCommGroup T₁] [Module R T₁]

/-- The differential `(x, y) ↦ (d x, p x - δ y)` of the cone of a projection, from one parity to
the other. -/
def coneDiff (d : C₁ →ₗ[R] C₀) (p : C₁ →ₗ[R] S₁) (δ : S₀ →ₗ[R] S₁) :
    C₁ × S₀ →ₗ[R] C₀ × S₁ :=
  (d ∘ₗ fst R C₁ S₀).prod (p ∘ₗ fst R C₁ S₀ - δ ∘ₗ snd R C₁ S₀)

/-- The homotopy `(x, y) ↦ (h x + i y, 0)` of the cone of a projection. -/
def coneHtpy (h : C₁ →ₗ[R] C₀) (i : S₀ →ₗ[R] C₀) : C₁ × S₀ →ₗ[R] C₀ × S₁ :=
  (h.coprod i).prod 0

/-- The map from the odd to the even part of the cone whose determinant is the torsion of a
contraction. -/
def torsionMap (d h : C₁ →ₗ[R] C₀) (p : C₁ →ₗ[R] S₁) (i : S₀ →ₗ[R] C₀) (δ : S₀ →ₗ[R] S₁) :
    C₁ × S₀ →ₗ[R] C₀ × S₁ :=
  coneDiff d p δ + coneHtpy h i

@[simp] theorem coneDiff_apply (d : C₁ →ₗ[R] C₀) (p : C₁ →ₗ[R] S₁) (δ : S₀ →ₗ[R] S₁) (x : C₁)
    (y : S₀) : coneDiff d p δ (x, y) = (d x, p x - δ y) := rfl

@[simp] theorem coneHtpy_apply (h : C₁ →ₗ[R] C₀) (i : S₀ →ₗ[R] C₀) (x : C₁) (y : S₀) :
    coneHtpy (S₁ := S₁) h i (x, y) = (h x + i y, 0) := rfl

@[simp] theorem torsionMap_apply (d h : C₁ →ₗ[R] C₀) (p : C₁ →ₗ[R] S₁) (i : S₀ →ₗ[R] C₀)
    (δ : S₀ →ₗ[R] S₁) (x : C₁) (y : S₀) :
    torsionMap d h p i δ (x, y) = (d x + (h x + i y), p x - δ y) := by
  simp [torsionMap]

/-- The filtration of the cone by degree: the small complex is shifted up by one. -/
def coneFiltration (F : ℕ → Submodule R C₁) (G : ℕ → Submodule R S₀) (q : ℕ) :
    Submodule R (C₁ × S₀) :=
  (F q).prod (G (q - 1))

/-- The equations of a special contraction of a folded complex at one parity. -/
structure IsContractionPart (d₀ : C₀ →ₗ[R] C₁) (d₁ : C₁ →ₗ[R] C₀) (δ₀ : S₀ →ₗ[R] S₁)
    (δ₁ : S₁ →ₗ[R] S₀) (i₀ : S₀ →ₗ[R] C₀) (i₁ : S₁ →ₗ[R] C₁) (p₀ : C₀ →ₗ[R] S₀)
    (p₁ : C₁ →ₗ[R] S₁) (h₀ : C₀ →ₗ[R] C₁) (h₁ : C₁ →ₗ[R] C₀) : Prop where
  /-- The differential squares to zero. -/
  d_d (x : C₀) : d₁ (d₀ x) = 0
  /-- The differential of the small complex squares to zero. -/
  δ_δ (x : S₀) : δ₁ (δ₀ x) = 0
  /-- The inclusion is a chain map. -/
  map_incl (x : S₀) : d₀ (i₀ x) = i₁ (δ₀ x)
  /-- The projection is a chain map. -/
  map_proj (x : C₀) : p₁ (d₀ x) = δ₀ (p₀ x)
  /-- The projection splits the inclusion. -/
  proj_incl (x : S₀) : p₀ (i₀ x) = x
  /-- The homotopy joins the projection to the identity. -/
  homotopy (x : C₀) : d₁ (h₀ x) + h₁ (d₀ x) = x - i₀ (p₀ x)
  /-- The homotopy vanishes on the small complex. -/
  htpy_incl (x : S₀) : h₀ (i₀ x) = 0
  /-- The image of the homotopy projects to zero. -/
  proj_htpy (x : C₀) : p₁ (h₀ x) = 0
  /-- The homotopy squares to zero. -/
  htpy_htpy (x : C₀) : h₁ (h₀ x) = 0

namespace IsContractionPart

variable {d₀ : C₀ →ₗ[R] C₁} {d₁ : C₁ →ₗ[R] C₀} {δ₀ : S₀ →ₗ[R] S₁} {δ₁ : S₁ →ₗ[R] S₀}
  {i₀ i₀' : S₀ →ₗ[R] C₀} {i₁ i₁' : S₁ →ₗ[R] C₁} {p₀ p₀' : C₀ →ₗ[R] S₀}
  {p₁ p₁' : C₁ →ₗ[R] S₁} {h₀ h₀' : C₀ →ₗ[R] C₁} {h₁ h₁' : C₁ →ₗ[R] C₀}

/-- The cone differential squares to zero. -/
theorem coneDiff_coneDiff (H : IsContractionPart d₀ d₁ δ₀ δ₁ i₀ i₁ p₀ p₁ h₀ h₁)
    (H' : IsContractionPart d₁ d₀ δ₁ δ₀ i₁ i₀ p₁ p₀ h₁ h₀) (z : C₀ × S₁) :
    coneDiff d₁ p₁ δ₀ (coneDiff d₀ p₀ δ₁ z) = 0 := by
  obtain ⟨x, y⟩ := z
  simp [H.d_d, H.map_proj, H'.δ_δ]

/-- A contraction makes the cone of its projection acyclic. -/
theorem cone_homotopy (H : IsContractionPart d₀ d₁ δ₀ δ₁ i₀ i₁ p₀ p₁ h₀ h₁)
    (H' : IsContractionPart d₁ d₀ δ₁ δ₀ i₁ i₀ p₁ p₀ h₁ h₀) (z : C₀ × S₁) :
    coneDiff d₁ p₁ δ₀ (coneHtpy h₀ i₁ z) + coneHtpy h₁ i₀ (coneDiff d₀ p₀ δ₁ z) = z := by
  obtain ⟨x, y⟩ := z
  have e : d₁ (h₀ x) = x - i₀ (p₀ x) - h₁ (d₀ x) := eq_sub_of_add_eq (H.homotopy x)
  simp [e, H'.map_incl, H.proj_htpy, H'.proj_incl]
  abel

/-- The torsion maps of the two parities are inverse to each other. -/
theorem torsionMap_torsionMap (H : IsContractionPart d₀ d₁ δ₀ δ₁ i₀ i₁ p₀ p₁ h₀ h₁)
    (H' : IsContractionPart d₁ d₀ δ₁ δ₀ i₁ i₀ p₁ p₀ h₁ h₀) (z : C₀ × S₁) :
    torsionMap d₁ h₁ p₁ i₀ δ₀ (torsionMap d₀ h₀ p₀ i₁ δ₁ z) = z := by
  have h₂ : coneHtpy (S₁ := S₁) h₁ i₀ (coneHtpy (S₁ := S₀) h₀ i₁ z) = 0 := by
    obtain ⟨x, y⟩ := z
    simp [H.htpy_htpy, H'.htpy_incl]
  have h₃ := cone_homotopy H H' z
  simp only [torsionMap, add_apply, map_add, coneDiff_coneDiff H H', h₂, zero_add, add_zero]
  rw [add_comm, h₃]

/-- The torsion map as a linear equivalence. -/
def torsionEquiv (H : IsContractionPart d₀ d₁ δ₀ δ₁ i₀ i₁ p₀ p₁ h₀ h₁)
    (H' : IsContractionPart d₁ d₀ δ₁ δ₀ i₁ i₀ p₁ p₀ h₁ h₀) : (C₁ × S₀) ≃ₗ[R] (C₀ × S₁) :=
  LinearEquiv.ofLinearMap (torsionMap d₁ h₁ p₁ i₀ δ₀) (torsionMap d₀ h₀ p₀ i₁ δ₁)
    (LinearMap.ext (torsionMap_torsionMap H H')) (LinearMap.ext (torsionMap_torsionMap H' H))

variable {F₀ : ℕ → Submodule R C₀} {F₁ : ℕ → Submodule R C₁} {G₀ : ℕ → Submodule R S₀}
  {G₁ : ℕ → Submodule R S₁}

/-- The filtration of the cone is a degree filtration. -/
theorem isDegreeFiltration_cone (hF : IsDegreeFiltration F₁) (hG : IsDegreeFiltration G₀) :
    IsDegreeFiltration (coneFiltration F₁ G₀) where
  mono a b hab := Submodule.prod_mono (hF.mono hab) (hG.mono (Nat.sub_le_sub_right hab 1))
  bot := by simp [coneFiltration, hF.bot, hG.bot]
  top := by
    obtain ⟨n, hn⟩ := hF.top
    obtain ⟨m, hm⟩ := hG.top
    refine ⟨max n (m + 1), eq_top_iff.2 fun z _ => ⟨?_, ?_⟩⟩
    · exact hF.mono (le_max_left _ _) (hn ▸ Submodule.mem_top)
    · exact hG.mono (Nat.le_sub_one_of_lt (le_max_right n (m + 1))) (hm ▸ Submodule.mem_top)

/-- The cone differential raises the degree. -/
theorem raisesDegree_coneDiff (hG : IsDegreeFiltration G₀) (hd : RaisesDegree F₁ F₀ d₁)
    (hp : KeepsDegree F₁ G₁ p₁) (hδ : RaisesDegree G₀ G₁ δ₀) :
    RaisesDegree (coneFiltration F₁ G₀) (coneFiltration F₀ G₁) (coneDiff d₁ p₁ δ₀) := by
  rintro q ⟨x, y⟩ ⟨hx, hy⟩
  refine ⟨hd q x hx, sub_mem (hp q x hx) ?_⟩
  cases q with
  | zero => simp_all [hG.bot]
  | succ q => exact hδ q y hy

/-- The cone homotopy lowers the degree. -/
theorem lowersDegree_coneHtpy (hh : LowersDegree F₁ F₀ h₁) (hi : KeepsDegree G₀ F₀ i₀) :
    LowersDegree (coneFiltration F₁ G₀) (coneFiltration F₀ G₁) (coneHtpy h₁ i₀) := by
  rintro q ⟨x, y⟩ ⟨hx, hy⟩
  exact ⟨add_mem (hh q x hx) (hi q y hy), zero_mem _⟩

variable {ι₀ ι₁ κ₀ κ₁ : Type*} [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁]
  [Fintype κ₀] [DecidableEq κ₀] [Fintype κ₁] [DecidableEq κ₁]
  (bC₀ : Basis ι₀ R C₀) (bC₁ : Basis ι₁ R C₁) (bS₀ : Basis κ₀ R S₀) (bS₁ : Basis κ₁ R S₁)

/-- **The torsion depends only on the homotopy class of the projection.**  Two contractions of
the same complexes whose projections differ by `δ s + s d` have the same torsion. -/
theorem sqTorsion_eq_of_projHomotopy [IsDomain R]
    (H : IsContractionPart d₀ d₁ δ₀ δ₁ i₀ i₁ p₀ p₁ h₀ h₁)
    (H' : IsContractionPart d₁ d₀ δ₁ δ₀ i₁ i₀ p₁ p₀ h₁ h₀)
    (K : IsContractionPart d₀ d₁ δ₀ δ₁ i₀' i₁' p₀' p₁' h₀' h₁')
    (K' : IsContractionPart d₁ d₀ δ₁ δ₀ i₁' i₀' p₁' p₀' h₁' h₀')
    {s₀ : C₀ →ₗ[R] S₁} {s₁ : C₁ →ₗ[R] S₀} (hs₀ : ∀ x, p₀' x = p₀ x + δ₁ (s₀ x) + s₁ (d₀ x))
    (hs₁ : ∀ x, p₁' x = p₁ x + δ₀ (s₁ x) + s₀ (d₁ x))
    (hF₀ : IsDegreeFiltration F₀) (hF₁ : IsDegreeFiltration F₁) (hG₀ : IsDegreeFiltration G₀)
    (hG₁ : IsDegreeFiltration G₁) (hd₀ : RaisesDegree F₀ F₁ d₀) (hd₁ : RaisesDegree F₁ F₀ d₁)
    (hδ₀ : RaisesDegree G₀ G₁ δ₀) (hδ₁ : RaisesDegree G₁ G₀ δ₁) (hp₀ : KeepsDegree F₀ G₀ p₀)
    (hp₁ : KeepsDegree F₁ G₁ p₁) (hi₀ : KeepsDegree G₀ F₀ i₀) (hi₁ : KeepsDegree G₁ F₁ i₁)
    (hh₀ : LowersDegree F₀ F₁ h₀) (hh₁ : LowersDegree F₁ F₀ h₁)
    (hi₀' : KeepsDegree G₀ F₀ i₀') (hh₁' : LowersDegree F₁ F₀ h₁')
    (hls₀ : LowersDegree F₀ G₁ s₀) (hls₁ : LowersDegree F₁ G₀ s₁) :
    sqDet (bC₁.prod bS₀) (bC₀.prod bS₁) (torsionMap d₁ h₁' p₁' i₀' δ₀) =
      sqDet (bC₁.prod bS₀) (bC₀.prod bS₁) (torsionMap d₁ h₁ p₁ i₀ δ₀) := by
  let U₁ : C₁ × S₀ →ₗ[R] C₁ × S₀ :=
    (fst R C₁ S₀).prod (s₁ ∘ₗ fst R C₁ S₀ + snd R C₁ S₀)
  let U₀ : C₀ × S₁ →ₗ[R] C₀ × S₁ :=
    (fst R C₀ S₁).prod (s₀ ∘ₗ fst R C₀ S₁ + snd R C₀ S₁)
  let V₁ : C₁ × S₀ →ₗ[R] C₁ × S₀ :=
    (fst R C₁ S₀).prod (-(s₁ ∘ₗ fst R C₁ S₀) + snd R C₁ S₀)
  let V₀ : C₀ × S₁ →ₗ[R] C₀ × S₁ :=
    (fst R C₀ S₁).prod (-(s₀ ∘ₗ fst R C₀ S₁) + snd R C₀ S₁)
  have hUV₁ : ∀ z, U₁ (V₁ z) = z := fun z => by simp [U₁, V₁]
  have hUV₀ : ∀ z, U₀ (V₀ z) = z := fun z => by simp [U₀, V₀]
  have hVU₀ : ∀ z, V₀ (U₀ z) = z := fun z => by simp [U₀, V₀]
  have hVU₁ : ∀ z, V₁ (U₁ z) = z := fun z => by simp [U₁, V₁]
  have hDU₁ : ∀ z, coneDiff d₁ p₁' δ₀ (U₁ z) = U₀ (coneDiff d₁ p₁ δ₀ z) := by
    rintro ⟨x, y⟩
    simp [U₁, U₀, hs₁]
    abel
  have hDU₀ : ∀ z, coneDiff d₀ p₀' δ₁ (U₀ z) = U₁ (coneDiff d₀ p₀ δ₁ z) := by
    rintro ⟨x, y⟩
    simp [U₁, U₀, hs₀]
    abel
  have hdet : ∀ z : C₁ × S₀, torsionMap d₁ h₁' p₁' i₀' δ₀ z =
      U₀ ((coneDiff d₁ p₁ δ₀ + V₀ ∘ₗ coneHtpy h₁' i₀' ∘ₗ U₁) (V₁ z)) := by
    intro z
    simp only [torsionMap, add_apply, comp_apply, map_add, ← hDU₁, hUV₁, hUV₀]
  have key : sqDet (bC₁.prod bS₀) (bC₀.prod bS₁)
      (coneDiff d₁ p₁ δ₀ + V₀ ∘ₗ coneHtpy h₁' i₀' ∘ₗ U₁) =
      sqDet (bC₁.prod bS₀) (bC₀.prod bS₁) (torsionMap d₁ h₁ p₁ i₀ δ₀) := by
    refine sqTorsion_eq_of_homotopies (d₀ := coneDiff d₀ p₀ δ₁) (k₀ := coneHtpy h₀ i₁)
      (k₀' := V₁ ∘ₗ coneHtpy h₀' i₁' ∘ₗ U₀) _ _ (isDegreeFiltration_cone hF₀ hG₁)
      (isDegreeFiltration_cone hF₁ hG₀) (raisesDegree_coneDiff hG₁ hd₀ hp₀ hδ₁)
      (raisesDegree_coneDiff hG₀ hd₁ hp₁ hδ₀) (lowersDegree_coneHtpy hh₀ hi₁)
      (lowersDegree_coneHtpy hh₁ hi₀) ?_ (coneDiff_coneDiff H H') (coneDiff_coneDiff H' H)
      (cone_homotopy H H') (cone_homotopy H' H) ?_
    · rintro q ⟨x, y⟩ ⟨hx, hy⟩
      have hy' : s₁ x + y ∈ G₀ q := add_mem (hls₁ q x hx) hy
      have ha : h₁' x + i₀' (s₁ x + y) ∈ F₀ q := add_mem (hh₁' q x hx) (hi₀' q _ hy')
      refine ⟨by simpa [V₀, U₁] using ha, ?_⟩
      suffices -s₀ (h₁' x + i₀' (s₁ x + y)) ∈ G₁ (q - 1) by simpa [V₀, U₁] using this
      refine neg_mem ?_
      cases q with
      | zero =>
        rw [hF₀.bot, Submodule.mem_bot] at ha
        rw [ha, map_zero]
        exact zero_mem _
      | succ q => exact hls₀ q _ ha
    · intro z
      have := cone_homotopy K' K (U₁ z)
      simp only [comp_apply]
      have h₁ : coneDiff d₀ p₀ δ₁ (V₀ (coneHtpy h₁' i₀' (U₁ z))) =
          V₁ (coneDiff d₀ p₀' δ₁ (coneHtpy h₁' i₀' (U₁ z))) := by
        conv_rhs => rw [← hUV₀ (coneHtpy h₁' i₀' (U₁ z)), hDU₀, hVU₁]
      rw [h₁, ← hDU₁, ← map_add, this, hVU₁]
  have hU : sqDet (bC₀.prod bS₁) (bC₀.prod bS₁) U₀ = 1 := by
    rw [sqDet_of_lowerTriangular bC₀ bC₀ bS₁ bS₁ (Equiv.refl _) (Equiv.refl _) id s₀ id U₀
      (by intros; simp [U₀])]
    simp [sqDet_self]
  have hV : sqDet (bC₁.prod bS₀) (bC₁.prod bS₀) V₁ = 1 := by
    rw [sqDet_of_lowerTriangular bC₁ bC₁ bS₀ bS₀ (Equiv.refl _) (Equiv.refl _) id (-s₁) id V₁
      (by intros; simp [V₁])]
    simp [sqDet_self]
  obtain ⟨e⟩ := nonempty_index_equiv (bC₁.prod bS₀) (bC₀.prod bS₁) (torsionEquiv H H')
  rw [show torsionMap d₁ h₁' p₁' i₀' δ₀ = U₀ ∘ₗ
      ((coneDiff d₁ p₁ δ₀ + V₀ ∘ₗ coneHtpy h₁' i₀' ∘ₗ U₁) ∘ₗ V₁) from LinearMap.ext hdet,
    sqDet_comp (bC₁.prod bS₀) (bC₀.prod bS₁) _ e,
    sqDet_comp (bC₁.prod bS₀) (bC₁.prod bS₀) _ (Equiv.refl _), hU, hV, key, one_mul, mul_one]

/-- **With zero differential on the small complex, the torsion depends only on the projection of
cocycles**, that is on the bases of the cohomology. -/
theorem sqTorsion_eq_of_cocycles [IsDomain R]
    (H : IsContractionPart d₀ d₁ 0 0 i₀ i₁ p₀ p₁ h₀ h₁)
    (H' : IsContractionPart d₁ d₀ 0 0 i₁ i₀ p₁ p₀ h₁ h₀)
    (K : IsContractionPart d₀ d₁ 0 0 i₀' i₁' p₀' p₁' h₀' h₁')
    (K' : IsContractionPart d₁ d₀ 0 0 i₁' i₀' p₁' p₀' h₁' h₀')
    (hz₀ : ∀ x, d₀ x = 0 → p₀' x = p₀ x) (hz₁ : ∀ x, d₁ x = 0 → p₁' x = p₁ x)
    (hF₀ : IsDegreeFiltration F₀) (hF₁ : IsDegreeFiltration F₁) (hG₀ : IsDegreeFiltration G₀)
    (hG₁ : IsDegreeFiltration G₁) (hd₀ : RaisesDegree F₀ F₁ d₀) (hd₁ : RaisesDegree F₁ F₀ d₁)
    (hp₀ : KeepsDegree F₀ G₀ p₀) (hp₁ : KeepsDegree F₁ G₁ p₁) (hi₀ : KeepsDegree G₀ F₀ i₀)
    (hi₁ : KeepsDegree G₁ F₁ i₁) (hh₀ : LowersDegree F₀ F₁ h₀) (hh₁ : LowersDegree F₁ F₀ h₁)
    (hi₀' : KeepsDegree G₀ F₀ i₀') (hh₁' : LowersDegree F₁ F₀ h₁')
    (hp₀' : KeepsDegree F₀ G₀ p₀') (hp₁' : KeepsDegree F₁ G₁ p₁') :
    sqDet (bC₁.prod bS₀) (bC₀.prod bS₁) (torsionMap d₁ h₁' p₁' i₀' 0) =
      sqDet (bC₁.prod bS₀) (bC₀.prod bS₁) (torsionMap d₁ h₁ p₁ i₀ 0) := by
  have h0 : ∀ x, p₀' x = p₀ x + (p₀' - p₀) (h₁ (d₀ x)) := fun x => by
    have e := hz₀ (d₁ (h₀ x)) (H'.d_d _)
    have e' := hz₀ (i₀ (p₀ x)) (by simp [H.map_incl])
    rw [eq_sub_of_add_eq' (H.homotopy x)]
    simp [e, e']
  have h1 : ∀ x, p₁' x = p₁ x + (p₁' - p₁) (h₀ (d₁ x)) := fun x => by
    have e := hz₁ (d₀ (h₁ x)) (H.d_d _)
    have e' := hz₁ (i₁ (p₁ x)) (by simp [H'.map_incl])
    rw [eq_sub_of_add_eq' (H'.homotopy x)]
    simp [e, e']
  exact sqTorsion_eq_of_projHomotopy bC₀ bC₁ bS₀ bS₁ H H' K K'
    (s₀ := (p₁' - p₁) ∘ₗ h₀) (s₁ := (p₀' - p₀) ∘ₗ h₁) (fun x => by simpa using h0 x)
    (fun x => by simpa using h1 x) hF₀ hF₁ hG₀ hG₁ hd₀ hd₁ (fun _ _ _ => zero_mem _)
    (fun _ _ _ => zero_mem _) hp₀ hp₁ hi₀ hi₁ hh₀ hh₁ hi₀' hh₁'
    (fun q x hx => sub_mem (hp₁' q _ (hh₀ q x hx)) (hp₁ q _ (hh₀ q x hx)))
    (fun q x hx => sub_mem (hp₀' q _ (hh₁ q x hx)) (hp₀ q _ (hh₁ q x hx)))

variable {ν₀ ν₁ : Type*} [Fintype ν₀] [DecidableEq ν₀] [Fintype ν₁] [DecidableEq ν₁]
  (bT₀ : Basis ν₀ R T₀) (bT₁ : Basis ν₁ R T₁)

/-- **The torsion of a composite contraction is the product of the torsions.** -/
theorem sqTorsion_comp [IsDomain R]
    {ε₀ : T₀ →ₗ[R] T₁} {ε₁ : T₁ →ₗ[R] T₀} {j₀ : T₀ →ₗ[R] S₀} {j₁ : T₁ →ₗ[R] S₁}
    {q₀ : S₀ →ₗ[R] T₀} {q₁ : S₁ →ₗ[R] T₁} {k₀ : S₀ →ₗ[R] S₁} {k₁ : S₁ →ₗ[R] S₀}
    (H : IsContractionPart d₀ d₁ δ₀ δ₁ i₀ i₁ p₀ p₁ h₀ h₁)
    (H' : IsContractionPart d₁ d₀ δ₁ δ₀ i₁ i₀ p₁ p₀ h₁ h₀)
    (K : IsContractionPart δ₀ δ₁ ε₀ ε₁ j₀ j₁ q₀ q₁ k₀ k₁)
    (K' : IsContractionPart δ₁ δ₀ ε₁ ε₀ j₁ j₀ q₁ q₀ k₁ k₀) :
    sqDet (bC₁.prod bT₀) (bC₀.prod bT₁)
        (torsionMap d₁ (h₁ + i₀ ∘ₗ k₁ ∘ₗ p₁) (q₁ ∘ₗ p₁) (i₀ ∘ₗ j₀) ε₀) =
      sqDet (bC₁.prod bS₀) (bC₀.prod bS₁) (torsionMap d₁ h₁ p₁ i₀ δ₀) *
        sqDet (bS₁.prod bT₀) (bS₀.prod bT₁) (torsionMap δ₁ k₁ q₁ j₀ ε₀) := by
  obtain ⟨e₁⟩ := nonempty_index_equiv (bC₁.prod bS₀) (bC₀.prod bS₁) (torsionEquiv H H')
  obtain ⟨e₂⟩ := nonempty_index_equiv (bS₁.prod bT₀) (bS₀.prod bT₁) (torsionEquiv K K')
  have hc₁ := Fintype.card_congr e₁
  have hc₂ := Fintype.card_congr e₂
  simp only [Fintype.card_sum] at hc₁ hc₂
  obtain ⟨e⟩ : Nonempty (ι₁ ⊕ ν₀ ≃ ι₀ ⊕ ν₁) :=
    ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_sum]; omega)⟩
  -- the spaces that are passed through, with their bases
  let bX := (bC₁.prod bT₀).prod bS₀
  let bP := (bC₁.prod bS₀).prod bT₀
  let bQ := (bC₀.prod bS₁).prod bT₀
  let bA := bC₀.prod (bS₁.prod bT₀)
  let bB := bC₀.prod (bS₀.prod bT₁)
  let bD := (bC₀.prod bS₀).prod bT₁
  let bY := (bC₀.prod bT₁).prod bS₀
  let σ : (C₁ × T₀) × S₀ →ₗ[R] (C₁ × S₀) × T₀ :=
    ((fst R C₁ T₀ ∘ₗ fst R _ _).prod (snd R _ _)).prod (snd R C₁ T₀ ∘ₗ fst R _ _)
  let τ : (C₀ × S₀) × T₁ →ₗ[R] (C₀ × T₁) × S₀ :=
    ((fst R C₀ S₀ ∘ₗ fst R _ _).prod (snd R _ _)).prod (snd R C₀ S₀ ∘ₗ fst R _ _)
  let W : C₀ × S₀ →ₗ[R] C₀ × S₀ :=
    (fst R C₀ S₀ - i₀ ∘ₗ p₀ ∘ₗ fst R C₀ S₀ + i₀ ∘ₗ snd R C₀ S₀).prod (p₀ ∘ₗ fst R C₀ S₀)
  let U : (C₁ × T₀) × S₀ →ₗ[R] (C₁ × T₀) × S₀ :=
    (fst R _ _).prod (-(δ₁ ∘ₗ p₁ ∘ₗ fst R C₁ T₀ ∘ₗ fst R _ _) + snd R _ _)
  let F₁ := (torsionMap d₁ h₁ p₁ i₀ δ₀).prodMap (id : T₀ →ₗ[R] T₀)
  let F₂ := (id : C₀ →ₗ[R] C₀).prodMap (torsionMap δ₁ k₁ q₁ j₀ ε₀)
  let W' := W.prodMap (id : T₁ →ₗ[R] T₁)
  let α : (C₀ × S₁) × T₀ →ₗ[R] C₀ × (S₁ × T₀) :=
    (fst R C₀ S₁ ∘ₗ fst R _ _).prod ((snd R C₀ S₁ ∘ₗ fst R _ _).prod (snd R _ _))
  let β : C₀ × (S₀ × T₁) →ₗ[R] (C₀ × S₀) × T₁ :=
    ((fst R C₀ _).prod (fst R S₀ T₁ ∘ₗ snd R C₀ _)).prod (snd R S₀ T₁ ∘ₗ snd R C₀ _)
  have hU : sqDet bX bX U = 1 := by
    rw [sqDet_of_lowerTriangular _ _ _ _ (Equiv.refl _) (Equiv.refl _) id
      (-(δ₁ ∘ₗ p₁ ∘ₗ fst R C₁ T₀)) id U (by intros; simp [U])]
    simp [sqDet_self]
  have hσ : sqDet bX bP σ = 1 :=
    sqDet_of_apply_basis _ _ ⟨fun a => a.elim (Sum.elim (fun a => .inl (.inl a)) .inr)
        (fun b => .inl (.inr b)), fun a => a.elim (Sum.elim (fun a => .inl (.inl a)) .inr)
        (fun b => .inl (.inr b)), by rintro ((a | a) | a) <;> rfl,
        by rintro ((a | a) | a) <;> rfl⟩ _
      (by rintro ((a | a) | a) <;> simp [σ, bX, bP, Basis.prod_apply])
  have hτ : sqDet bD bY τ = 1 :=
    sqDet_of_apply_basis _ _ ⟨fun a => a.elim (Sum.elim (fun a => .inl (.inl a)) .inr)
        (fun b => .inl (.inr b)), fun a => a.elim (Sum.elim (fun a => .inl (.inl a)) .inr)
        (fun b => .inl (.inr b)), by rintro ((a | a) | a) <;> rfl,
        by rintro ((a | a) | a) <;> rfl⟩ _
      (by rintro ((a | a) | a) <;> simp [τ, bD, bY, Basis.prod_apply])
  have hα : sqDet bQ bA α = 1 :=
    sqDet_of_apply_basis _ _ (Equiv.sumAssoc _ _ _) _
      (by rintro ((a | a) | a) <;> simp [α, bQ, bA, Basis.prod_apply])
  have hβ : sqDet bB bD β = 1 :=
    sqDet_of_apply_basis _ _ (Equiv.sumAssoc _ _ _).symm _
      (by rintro (a | (a | a)) <;> simp [β, bB, bD, Basis.prod_apply])
  have hF₁' : sqDet bP bQ F₁ =
      sqDet (bC₁.prod bS₀) (bC₀.prod bS₁) (torsionMap d₁ h₁ p₁ i₀ δ₀) := by
    rw [sqDet_of_upperTriangular _ _ _ _ e₁ (Equiv.refl _) (torsionMap d₁ h₁ p₁ i₀ δ₀) 0 id F₁
      (by intros; simp [F₁])]
    simp [sqDet_self]
  have hF₂' : sqDet bA bB F₂ =
      sqDet (bS₁.prod bT₀) (bS₀.prod bT₁) (torsionMap δ₁ k₁ q₁ j₀ ε₀) := by
    rw [sqDet_of_upperTriangular _ _ _ _ (Equiv.refl _) e₂ id 0 (torsionMap δ₁ k₁ q₁ j₀ ε₀) F₂
      (by intros; simp [F₂])]
    simp [sqDet_self]
  have hW : sqDet bD bD W' = 1 := by
    have hWW : W ∘ₗ W = id := LinearMap.ext fun z => by
      obtain ⟨u, v⟩ := z
      simp [W, H.proj_incl]
    rw [sqDet_of_upperTriangular _ _ _ _ (Equiv.refl _) (Equiv.refl _) W 0 id W'
      (by intros; simp [W']), sqDet_self, sqDet_self, det_id, one_pow, mul_one, pow_two,
      ← det_comp, hWW, det_id]
  let G := τ ∘ₗ W' ∘ₗ β ∘ₗ F₂ ∘ₗ α ∘ₗ F₁ ∘ₗ σ ∘ₗ U
  have hG : sqDet bX bY G = sqDet (bC₁.prod bS₀) (bC₀.prod bS₁) (torsionMap d₁ h₁ p₁ i₀ δ₀) *
      sqDet (bS₁.prod bT₀) (bS₀.prod bT₁) (torsionMap δ₁ k₁ q₁ j₀ ε₀) := by
    have eX : (ι₁ ⊕ ν₀) ⊕ κ₀ ≃ (ι₀ ⊕ κ₁) ⊕ ν₀ :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_sum]; omega)
    have eB : (ι₁ ⊕ ν₀) ⊕ κ₀ ≃ ι₀ ⊕ (κ₀ ⊕ ν₁) :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_sum]; omega)
    have eP : (ι₁ ⊕ ν₀) ⊕ κ₀ ≃ (ι₁ ⊕ κ₀) ⊕ ν₀ :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_sum]; omega)
    rw [show G = τ ∘ₗ (W' ∘ₗ (β ∘ₗ (F₂ ∘ₗ (α ∘ₗ (F₁ ∘ₗ (σ ∘ₗ U)))))) from rfl,
      sqDet_comp bX bD bY (eB.trans (Equiv.sumAssoc _ _ _).symm), hτ, mul_one,
      sqDet_comp bX bD bD (eB.trans (Equiv.sumAssoc _ _ _).symm), hW, mul_one,
      sqDet_comp bX bB bD eB, hβ, mul_one,
      sqDet_comp bX bA bB (eX.trans (Equiv.sumAssoc _ _ _)), hF₂',
      sqDet_comp bX bQ bA eX, hα, mul_one,
      sqDet_comp bX bP bQ eP, hF₁',
      sqDet_comp bX bX bP (Equiv.refl _), hσ, hU, mul_one, one_mul]
  rw [← hG, sqDet_of_upperTriangular _ _ _ _ e (Equiv.refl κ₀)
    (torsionMap d₁ (h₁ + i₀ ∘ₗ k₁ ∘ₗ p₁) (q₁ ∘ₗ p₁) (i₀ ∘ₗ j₀) ε₀)
    ((-(i₀ ∘ₗ k₁ ∘ₗ δ₀)).prod (-(q₁ ∘ₗ δ₀))) id G ?_]
  · simp [sqDet_self]
  rintro ⟨x, t⟩ y
  have hpd : p₀ (d₁ x) = δ₁ (p₁ x) := H'.map_proj x
  simp [G, σ, τ, W, W', U, F₁, F₂, α, β, hpd, H.δ_δ, H'.δ_δ, H'.proj_htpy, H.proj_incl]
  abel_nf
  simp

end IsContractionPart

section Glue

variable {A₀ A₁ B₀ B₁ : Type*} [AddCommGroup A₀] [Module R A₀] [AddCommGroup A₁] [Module R A₁]
  [AddCommGroup B₀] [Module R B₀] [AddCommGroup B₁] [Module R B₁]
  {ι₀ ι₁ κ₀ κ₁ μ₀ μ₁ ν₀ ν₁ : Type*} [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁]
  [Fintype κ₀] [DecidableEq κ₀] [Fintype κ₁] [DecidableEq κ₁] [Fintype μ₀] [DecidableEq μ₀]
  [Fintype μ₁] [DecidableEq μ₁] [Fintype ν₀] [DecidableEq ν₀] [Fintype ν₁] [DecidableEq ν₁]
  (bA₀ : Basis ι₀ R A₀) (bA₁ : Basis ι₁ R A₁) (bS₀ : Basis κ₀ R S₀) (bS₁ : Basis κ₁ R S₁)
  (bB₀ : Basis μ₀ R B₀) (bB₁ : Basis μ₁ R B₁) (bT₀ : Basis ν₀ R T₀) (bT₁ : Basis ν₁ R T₁)

/-- **The torsion of glued contractions is the product of the torsions.**  The complexes `A` and
`B` are glued by a map `φ` of degree one from `B` to `A`, the small complexes by `pA φ iB`, and
the homotopy, projection and inclusion are those of the parts, corrected by their composites
through `φ`. -/
theorem sqTorsion_glue (eA : ι₁ ⊕ κ₀ ≃ ι₀ ⊕ κ₁) (eB : μ₁ ⊕ ν₀ ≃ μ₀ ⊕ ν₁)
    {dA₁ hA₁ : A₁ →ₗ[R] A₀} {pA₁ : A₁ →ₗ[R] S₁} {iA₀ : S₀ →ₗ[R] A₀} {δA₀ : S₀ →ₗ[R] S₁}
    {dB₁ hB₁ : B₁ →ₗ[R] B₀} {pB₁ : B₁ →ₗ[R] T₁} {iB₀ : T₀ →ₗ[R] B₀} {δB₀ : T₀ →ₗ[R] T₁}
    (φ₁ : B₁ →ₗ[R] A₀) (φ₀ : B₀ →ₗ[R] A₁) :
    sqDet ((bA₁.prod bB₁).prod (bS₀.prod bT₀)) ((bA₀.prod bB₀).prod (bS₁.prod bT₁))
        (torsionMap ((dA₁.coprod φ₁).prod (dB₁ ∘ₗ snd R A₁ B₁))
          ((hA₁.coprod (-(hA₁ ∘ₗ φ₀ ∘ₗ hB₁))).prod (hB₁ ∘ₗ snd R A₁ B₁))
          ((pA₁.coprod (-(pA₁ ∘ₗ φ₀ ∘ₗ hB₁))).prod (pB₁ ∘ₗ snd R A₁ B₁))
          ((iA₀.coprod (-(hA₁ ∘ₗ φ₀ ∘ₗ iB₀))).prod (iB₀ ∘ₗ snd R S₀ T₀))
          ((δA₀.coprod (pA₁ ∘ₗ φ₀ ∘ₗ iB₀)).prod (δB₀ ∘ₗ snd R S₀ T₀))) =
      sqDet (bA₁.prod bS₀) (bA₀.prod bS₁) (torsionMap dA₁ hA₁ pA₁ iA₀ δA₀) *
        sqDet (bB₁.prod bT₀) (bB₀.prod bT₁) (torsionMap dB₁ hB₁ pB₁ iB₀ δB₀) := by
  let bX := (bA₁.prod bS₀).prod (bB₁.prod bT₀)
  let bY := (bA₀.prod bS₁).prod (bB₀.prod bT₁)
  let σ : (A₁ × B₁) × (S₀ × T₀) →ₗ[R] (A₁ × S₀) × (B₁ × T₀) :=
    (LinearEquiv.prodProdProdComm R A₁ B₁ S₀ T₀).toLinearMap
  let τ : (A₀ × S₁) × (B₀ × T₁) →ₗ[R] (A₀ × B₀) × (S₁ × T₁) :=
    (LinearEquiv.prodProdProdComm R A₀ S₁ B₀ T₁).toLinearMap
  let B : B₁ × T₀ →ₗ[R] A₀ × S₁ :=
    ((φ₁ - hA₁ ∘ₗ φ₀ ∘ₗ hB₁) ∘ₗ fst R B₁ T₀ - hA₁ ∘ₗ φ₀ ∘ₗ iB₀ ∘ₗ snd R B₁ T₀).prod
      (-(pA₁ ∘ₗ φ₀ ∘ₗ hB₁ ∘ₗ fst R B₁ T₀) - pA₁ ∘ₗ φ₀ ∘ₗ iB₀ ∘ₗ snd R B₁ T₀)
  let L := ((torsionMap dA₁ hA₁ pA₁ iA₀ δA₀).coprod B).prod
    (torsionMap dB₁ hB₁ pB₁ iB₀ δB₀ ∘ₗ snd R (A₁ × S₀) (B₁ × T₀))
  have hσ : sqDet ((bA₁.prod bB₁).prod (bS₀.prod bT₀)) bX σ = 1 :=
    sqDet_of_apply_basis _ _ (Equiv.sumSumSumComm ι₁ μ₁ κ₀ ν₀) _
      (by rintro ((a | a) | (a | a)) <;> simp [σ, bX, Basis.prod_apply])
  have hτ : sqDet bY ((bA₀.prod bB₀).prod (bS₁.prod bT₁)) τ = 1 :=
    sqDet_of_apply_basis _ _ (Equiv.sumSumSumComm ι₀ κ₁ μ₀ ν₁) _
      (by rintro ((a | a) | (a | a)) <;> simp [τ, bY, Basis.prod_apply])
  have hL : sqDet bX bY L = sqDet (bA₁.prod bS₀) (bA₀.prod bS₁)
      (torsionMap dA₁ hA₁ pA₁ iA₀ δA₀) *
        sqDet (bB₁.prod bT₀) (bB₀.prod bT₁) (torsionMap dB₁ hB₁ pB₁ iB₀ δB₀) :=
    sqDet_of_upperTriangular _ _ _ _ eA eB _ B _ L (fun _ _ => by simp [L])
  have h₁ : sqDet ((bA₁.prod bB₁).prod (bS₀.prod bT₀)) ((bA₀.prod bB₀).prod (bS₁.prod bT₁))
      (τ ∘ₗ (L ∘ₗ σ)) = sqDet bX bY L := by
    rw [sqDet_comp _ bY _ ((Equiv.sumSumSumComm ι₁ μ₁ κ₀ ν₀).trans (eA.sumCongr eB)),
      sqDet_comp _ bX bY (Equiv.sumSumSumComm ι₁ μ₁ κ₀ ν₀), hσ, hτ, one_mul, mul_one]
  rw [← hL, ← h₁]
  congr 1
  refine LinearMap.ext ?_
  rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩
  simp [σ, τ, L, B]
  abel_nf
  simp

end Glue

end Cone

end LinearMap
