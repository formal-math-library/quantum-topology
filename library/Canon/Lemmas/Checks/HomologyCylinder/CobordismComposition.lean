/-
The product of homology cylinders is the composition of homology cobordisms.
-/
import Canon.Lemmas.HomologyCylinder.Product
import Canon.Topology.ThreeManifold.HomologyCobordism.Basic

/-!
# The composition of homology cobordisms and the product of homology cylinders

The boundary of a homology cobordism `C` of `Σ` is parametrised by the boundary of `Σ × [0, 1]`,
with its vertical part `∂Σ × [0, 1]`; the composition `C₁ C₂` pastes the bottom of `C₁` to the top
of `C₂`. When each vertical segment is shrunk to a point, a homology cobordism becomes a homology
cylinder and the composition becomes the product.

## Main results

* `Checks.CobordismComposition.isProduct_iff_equivalent`: if `C₁`, `C₂` and `C₁ C₂` shrink to `M`,
  `N` and `P`, the products of `M` and `N` are the homology cylinders equivalent to `P`.
* `Checks.CobordismComposition.exists_isShrinking_iff`: the homology cylinders to which a mapping
  cylinder shrinks; the unit of the composition shrinks to the trivial cylinder.
-/

open Set Topology HomologyCylinder HomologyCobordism
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Checks.CobordismComposition

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ EF = 2)]
  {o : ManifoldOrientation (IF.prod (𝓡∂ 1)) (F × I)}
  {g : ℕ} {S : Surface.OneBoundary g}

/-- The segment of the boundary of a homology cobordism over a point of the surface. -/
def segment (C : HomologyCobordism F o) (x : F) : Set C :=
  C.boundaryMap '' {p | (p : F × I).1 = x}

/-- The map `q` shrinks the vertical segments of the homology cobordism `C`, those over the
boundary of the surface, and makes it the homology cylinder `M`. -/
structure IsShrinking (e : S.carrier ≃ₜ F) (C : HomologyCobordism F o) (M : HomologyCylinder S)
    (q : C(C, M.carrier)) : Prop where
  /-- The map is surjective. -/
  surjective : Function.Surjective q
  /-- Exactly the points of a vertical segment are identified. -/
  apply_eq_iff : ∀ a b, q a = q b ↔ a = b ∨ ∃ x ∈ IF.boundary F, a ∈ segment C x ∧ b ∈ segment C x
  /-- The top is the image of the top. -/
  plus : ∀ x, M.plus x = q (C.top (e x))
  /-- The bottom is the image of the bottom. -/
  minus : ∀ x, M.minus x = q (C.bottom (e x))

/-- The top end of the segment over a point lies on this segment. -/
theorem top_mem_segment (C : HomologyCobordism F o) (x : F) : C.top x ∈ segment C x :=
  ⟨cylinderTop x, rfl, rfl⟩

/-- The bottom end of the segment over a point lies on this segment. -/
theorem bottom_mem_segment (C : HomologyCobordism F o) (x : F) : C.bottom x ∈ segment C x :=
  ⟨cylinderBottom x, rfl, rfl⟩

/-- A map which is constant on the fibres of a shrinking is a map of the homology cylinder. -/
theorem IsShrinking.exists_desc {e : S.carrier ≃ₜ F} {C : HomologyCobordism F o}
    {M : HomologyCylinder S} {q : C(C, M.carrier)} (h : IsShrinking e C M q) {X : Type}
    [TopologicalSpace X] (f : C(C, X)) (hf : Function.FactorsThrough f q) :
    ∃ j : C(M.carrier, X), ∀ a, j (q a) = f a := by
  have := M.isTopologicalManifold.t2Space
  have hq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous h.surjective
  exact ⟨hq.lift f hf, fun a => DFunLike.congr_fun (hq.lift_comp f hf) a⟩

/-- **The composition is the product.** If the composition `C₁ C₂` of homology cobordisms, with the
bottom of `C₁` pasted to the top of `C₂`, and the factors shrink to homology cylinders, then these
are a product and its factors. -/
theorem isProduct_of_isComposition {e : S.carrier ≃ₜ F} {C₁ C₂ D : HomologyCobordism F o}
    (hD : C₁.IsComposition C₂ D) {M N P : HomologyCylinder S} {q₁ : C(C₁, M.carrier)}
    {q₂ : C(C₂, N.carrier)} {q : C(D, P.carrier)} (h₁ : IsShrinking e C₁ M q₁)
    (h₂ : IsShrinking e C₂ N q₂) (h : IsShrinking e D P q) : IsProduct M N P := by
  obtain ⟨i, j, hi, hj, hu, hij, hφi, hφj, -, -⟩ := hD
  have hpt : ∀ {x : F}, x ∈ IF.boundary F → ∀ t : I, ((x, t) : F × I) ∈ cylinderBoundary IF F :=
    fun hx t => Or.inr (Or.inr hx)
  have hI : ∀ {x : F}, x ∈ IF.boundary F → ∀ a, i a ∈ segment D x ↔ a ∈ segment C₁ x := by
    refine fun {x} hx a => ⟨?_, ?_⟩
    · rintro ⟨p, hp, e'⟩
      rcases le_total (1 / 2 : ℝ) (p : F × I).2 with ht | ht
      · let t : I := ⟨2 * ((p : F × I).2 : ℝ) - 1, by linarith, by linarith [(p : F × I).2.2.2]⟩
        rw [hφi p ⟨(x, t), hpt hx t⟩ ⟨hp.symm, rfl⟩] at e'
        exact ⟨_, rfl, hi.injective e'⟩
      · let t : I := ⟨2 * ((p : F × I).2 : ℝ), by linarith [(p : F × I).2.2.1], by linarith⟩
        rw [hφj p ⟨(x, t), hpt hx t⟩ ⟨hp.symm, rfl⟩] at e'
        obtain ⟨z, rfl, hz⟩ := (hij _ _).1 e'.symm
        have hz' := C₂.isEmbedding_boundaryMap.injective hz
        rw [show x = z from congrArg (fun p : cylinderBoundary IF F => (p : F × I).1) hz']
        exact bottom_mem_segment C₁ z
    · rintro ⟨p, hp, rfl⟩
      let t : I := ⟨(((p : F × I).2 : ℝ) + 1) / 2, by linarith [(p : F × I).2.2.1],
        by linarith [(p : F × I).2.2.2]⟩
      refine ⟨⟨(x, t), hpt hx t⟩, rfl, hφi _ p ⟨hp, ?_⟩⟩
      show ((p : F × I).2 : ℝ) = 2 * ((((p : F × I).2 : ℝ) + 1) / 2) - 1
      ring
  have hJ : ∀ {x : F}, x ∈ IF.boundary F → ∀ b, j b ∈ segment D x ↔ b ∈ segment C₂ x := by
    refine fun {x} hx b => ⟨?_, ?_⟩
    · rintro ⟨p, hp, e'⟩
      rcases le_total (1 / 2 : ℝ) (p : F × I).2 with ht | ht
      · let t : I := ⟨2 * ((p : F × I).2 : ℝ) - 1, by linarith, by linarith [(p : F × I).2.2.2]⟩
        rw [hφi p ⟨(x, t), hpt hx t⟩ ⟨hp.symm, rfl⟩] at e'
        obtain ⟨z, hz, rfl⟩ := (hij _ _).1 e'
        have hz' := C₁.isEmbedding_boundaryMap.injective hz
        rw [show x = z from congrArg (fun p : cylinderBoundary IF F => (p : F × I).1) hz']
        exact top_mem_segment C₂ z
      · let t : I := ⟨2 * ((p : F × I).2 : ℝ), by linarith [(p : F × I).2.2.1], by linarith⟩
        rw [hφj p ⟨(x, t), hpt hx t⟩ ⟨hp.symm, rfl⟩] at e'
        exact ⟨_, rfl, hj.injective e'⟩
    · rintro ⟨p, hp, rfl⟩
      let t : I := ⟨((p : F × I).2 : ℝ) / 2, by linarith [(p : F × I).2.2.1],
        by linarith [(p : F × I).2.2.2]⟩
      refine ⟨⟨(x, t), hpt hx t⟩, rfl, hφj _ p ⟨hp, ?_⟩⟩
      show ((p : F × I).2 : ℝ) = 2 * (((p : F × I).2 : ℝ) / 2)
      ring
  have hcI : ∀ a b, q (i a) = q (i b) ↔ q₁ a = q₁ b := fun a b => by
    rw [h.apply_eq_iff, h₁.apply_eq_iff, hi.injective.eq_iff]
    exact or_congr_right (exists_congr fun x => and_congr_right fun hx =>
      and_congr (hI hx a) (hI hx b))
  have hcJ : ∀ a b, q (j a) = q (j b) ↔ q₂ a = q₂ b := fun a b => by
    rw [h.apply_eq_iff, h₂.apply_eq_iff, hj.injective.eq_iff]
    exact or_congr_right (exists_congr fun x => and_congr_right fun hx =>
      and_congr (hJ hx a) (hJ hx b))
  obtain ⟨jM, hjM⟩ := h₁.exists_desc (q.comp i) fun a b => (hcI a b).2
  obtain ⟨jN, hjN⟩ := h₂.exists_desc (q.comp j) fun a b => (hcJ a b).2
  have hg : IsGlued N M jN jM := by
    refine ⟨P.isTopologicalManifold.t2Space, ?_, ?_, ?_, fun x => ?_, ?_⟩
    · intro b b' e'
      obtain ⟨b, rfl⟩ := h₂.surjective b
      obtain ⟨b', rfl⟩ := h₂.surjective b'
      rw [hjN, hjN] at e'
      exact (hcJ b b').1 e'
    · intro a a' e'
      obtain ⟨a, rfl⟩ := h₁.surjective a
      obtain ⟨a', rfl⟩ := h₁.surjective a'
      rw [hjM, hjM] at e'
      exact (hcI a a').1 e'
    · refine eq_univ_of_forall fun z => ?_
      obtain ⟨d, rfl⟩ := h.surjective z
      rcases hu.symm.subset (mem_univ d) with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inr ⟨q₁ a, hjM a⟩
      · exact Or.inl ⟨q₂ b, hjN b⟩
    · rw [h₂.plus, h₁.minus, hjN, hjM]
      exact congrArg q ((hij _ _).2 ⟨e x, rfl, rfl⟩).symm
    · intro b a e'
      obtain ⟨b, rfl⟩ := h₂.surjective b
      obtain ⟨a, rfl⟩ := h₁.surjective a
      rw [hjN, hjM] at e'
      rcases (h.apply_eq_iff _ _).1 e'.symm with e' | ⟨x, hx, ha, hb⟩
      · obtain ⟨z, rfl, rfl⟩ := (hij _ _).1 e'
        refine ⟨e.symm z, ?_, ?_⟩
        · rw [h₂.plus, e.apply_symm_apply]
        · rw [h₁.minus, e.apply_symm_apply]
      · refine ⟨e.symm x, ?_, ?_⟩
        · rw [h₂.plus, e.apply_symm_apply, h₂.apply_eq_iff]
          exact Or.inr ⟨x, hx, (hJ hx b).1 hb, top_mem_segment C₂ x⟩
        · rw [h₁.minus, e.apply_symm_apply, h₁.apply_eq_iff]
          exact Or.inr ⟨x, hx, (hI hx a).1 ha, bottom_mem_segment C₁ x⟩
  refine hg.isProduct (fun x => ?_) fun x => ?_
  · rw [h.minus, h₂.minus, hjN]
    exact congrArg q (hφj (cylinderBottom (e x)) (cylinderBottom (e x))
      ⟨rfl, (mul_zero (2 : ℝ)).symm⟩)
  · rw [h.plus, h₁.plus, hjM]
    exact congrArg q (hφi (cylinderTop (e x)) (cylinderTop (e x))
      ⟨rfl, show (1 : ℝ) = 2 * 1 - 1 by norm_num⟩)

/-- **The products are the shrunk compositions.** Let `C₁`, `C₂` and the composition `C₁ C₂` of
homology cobordisms shrink to `M`, `N` and `P`. The products of `M` and `N`, with `M` on top, are
the homology cylinders equivalent to `P`. -/
theorem isProduct_iff_equivalent {e : S.carrier ≃ₜ F} {C₁ C₂ D : HomologyCobordism F o}
    (hD : C₁.IsComposition C₂ D) {M N P : HomologyCylinder S} {q₁ : C(C₁, M.carrier)}
    {q₂ : C(C₂, N.carrier)} {q : C(D, P.carrier)} (h₁ : IsShrinking e C₁ M q₁)
    (h₂ : IsShrinking e C₂ N q₂) (h : IsShrinking e D P q) (Q : HomologyCylinder S) :
    IsProduct M N Q ↔ Equivalent P Q := by
  have hP := isProduct_of_isComposition hD h₁ h₂ h
  refine ⟨fun hQ => hP.equivalent hQ (.refl _) (.refl _), fun ⟨f, hp, hm, _⟩ => ?_⟩
  obtain ⟨jN, jM, hN, hM, hu, hg, hi, hbm, hbp⟩ := hP
  refine ⟨(f : C(P.carrier, Q.carrier)).comp jN, (f : C(P.carrier, Q.carrier)).comp jM,
    f.isEmbedding.comp hN, f.isEmbedding.comp hM, ?_, fun x => congrArg f (hg x),
    fun b a e' => hi b a (f.injective e'), fun x => ?_, fun x => ?_⟩
  · refine eq_univ_of_forall fun z => ?_
    rcases hu.symm.subset (mem_univ (f.symm z)) with ⟨b, hb⟩ | ⟨a, ha⟩
    · exact Or.inl ⟨b, (congrArg f hb).trans (f.apply_symm_apply z)⟩
    · exact Or.inr ⟨a, (congrArg f ha).trans (f.apply_symm_apply z)⟩
  · exact (hm x).symm.trans (congrArg f (hbm x))
  · exact (hp x).symm.trans (congrArg f (hbp x))

/-- **Mapping cylinders.** The homology cobordism with underlying manifold `Σ × [0, 1]` and with
bottom moved by `φ` shrinks to the mapping cylinder of `φ⁻¹`, and to no other homology cylinder. In
particular the unit of the composition shrinks to the trivial cylinder. -/
theorem exists_isShrinking_iff {e : S.carrier ≃ₜ F}
    (he : ∀ x, e x ∈ IF.boundary F ↔ x ∈ S.boundary) {φ : S.homeoGroup} {f : F ≃ₜ F}
    (hf : ∀ x, f (e x) = e ((φ : S.carrier ≃ₜ S.carrier) x)) {C : HomologyCobordism F o}
    (hC : C.IsMappingCylinder f) (M : HomologyCylinder S) :
    (∃ q, IsShrinking e C M q) ↔ M.IsMappingCylinder φ⁻¹ := by
  obtain ⟨Ψ, -, hΨ₀, hΨ⟩ := hC
  have hφ : ∀ x ∈ S.boundary, (φ : S.carrier ≃ₜ S.carrier) x = x := fun x hx => φ.2.1 x hx
  let Θ : S.carrier × I ≃ₜ C := (((φ : S.carrier ≃ₜ S.carrier).trans e).prodCongr
    (Homeomorph.refl I)).trans Ψ.toHomeomorph
  have hΘ : ∀ x t, Θ (x, t) = Ψ (e ((φ : S.carrier ≃ₜ S.carrier) x), t) := fun _ _ => rfl
  have hbot : ∀ x, C.bottom (e x) = Θ (x, 0) := fun x => by rw [hΨ₀, hf, hΘ]
  have htop : ∀ x, C.top (e x) = Θ (((φ⁻¹ : S.homeoGroup) : S.carrier ≃ₜ S.carrier) x, 1) :=
    fun x => by
      rw [hΘ, show (φ : S.carrier ≃ₜ S.carrier)
        (((φ⁻¹ : S.homeoGroup) : S.carrier ≃ₜ S.carrier) x) = x from
          (φ : S.carrier ≃ₜ S.carrier).apply_symm_apply x]
      exact hΨ (cylinderTop (e x)) one_ne_zero
  have hvert : ∀ x ∈ S.boundary, ∀ (t : I) (h : ((e x, t) : F × I) ∈ cylinderBoundary IF F),
      C.boundaryMap ⟨(e x, t), h⟩ = Θ (x, t) := by
    intro x hx t h
    by_cases ht : t = 0
    · subst ht
      exact hbot x
    · rw [hΘ, hφ x hx]
      exact hΨ ⟨(e x, t), h⟩ ht
  have hseg : ∀ x ∈ S.boundary, ∀ y t, Θ (y, t) ∈ segment C (e x) ↔ y = x := by
    refine fun x hx y t => ⟨?_, ?_⟩
    · rintro ⟨⟨⟨z, s⟩, hz⟩, rfl : z = e x, h⟩
      rw [hvert x hx] at h
      exact (congrArg Prod.fst (Θ.injective h)).symm
    · rintro rfl
      exact ⟨⟨(e y, t), Or.inr (Or.inr ((he y).2 hx))⟩, rfl, hvert y hx t _⟩
  have hpair : ∀ x y s t, (Θ (x, s) = Θ (y, t) ∨ ∃ z ∈ IF.boundary F,
      Θ (x, s) ∈ segment C z ∧ Θ (y, t) ∈ segment C z) ↔ x = y ∧ (s = t ∨ x ∈ S.boundary) := by
    intro x y s t
    rw [Θ.injective.eq_iff, Prod.mk.injEq, and_or_left]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨z, hz, h₁, h₂⟩
      obtain ⟨z, rfl⟩ := e.surjective z
      rw [hseg z ((he z).1 hz)] at h₁ h₂
      exact ⟨h₁.trans h₂.symm, h₁ ▸ (he z).1 hz⟩
    · rintro ⟨rfl, hx⟩
      exact ⟨e x, (he x).2 hx, (hseg x hx x s).2 rfl, (hseg x hx x t).2 rfl⟩
  constructor
  · rintro ⟨q, h⟩
    refine ⟨q.comp (Θ : C(S.carrier × I, C)), h.surjective.comp Θ.surjective, fun x y s t => ?_,
      fun x => ?_, fun x => ?_⟩
    · exact (h.apply_eq_iff _ _).trans (hpair x y s t)
    · exact (h.plus x).trans (congrArg q (htop x))
    · exact (h.minus x).trans (congrArg q (hbot x))
  · rintro ⟨q, hs, hq, hp, hm⟩
    refine ⟨q.comp (Θ.symm : C(C, S.carrier × I)), hs.comp Θ.symm.surjective, fun a b => ?_,
      fun x => ?_, fun x => ?_⟩
    · obtain ⟨⟨x, s⟩, rfl⟩ := Θ.surjective a
      obtain ⟨⟨y, t⟩, rfl⟩ := Θ.surjective b
      rw [hpair, ← hq]
      exact iff_of_eq (congrArg₂ (fun u v => q u = q v) (Θ.symm_apply_apply _)
        (Θ.symm_apply_apply _))
    · rw [hp, htop]
      exact congrArg q (Θ.symm_apply_apply _).symm
    · rw [hm, hbot]
      exact congrArg q (Θ.symm_apply_apply _).symm

end Checks.CobordismComposition
