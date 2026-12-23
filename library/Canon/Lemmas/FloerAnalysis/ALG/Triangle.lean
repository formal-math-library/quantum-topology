/-
The detection of exact triangles of complexes in characteristic two.
-/
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Detecting exact triangles

Let `A → B → C → A' → B' → C'` be chain maps `f, g, h, f', g'` between modules with endomorphisms
over a ring of characteristic two.  Suppose that the composites of two successive maps are
null-homotopic, by homotopies `H_A : A → C`, `H_B : B → A'`, `H_C : C → B'`, `H_{A'} : A' → C'`,
and put `ψ_A = h H_A + H_B f`, `ψ_B = f' H_B + H_C g`, `ψ_C = g' H_C + H_{A'} h`.

* `exact_at`: if `ψ_A` is surjective and `ψ_B` is injective on homology, the homology sequence is
  exact at `B`, in elementwise form.
* `exact_homology`: the same for any maps of the homology modules that are induced by `f` and `g`.
* `cone_injective`, `cone_surjective`: if moreover `ψ_A` is injective, `ψ_B` surjective and `ψ_C`
  injective on homology, the map `(a, b) ↦ H_A a + g b` from the mapping cone of `f` to `C` is
  bijective on homology.

No endomorphism is asked to square to zero.  In the application to a periodic sequence the maps
`ψ` are quasi-isomorphisms, which is the hypothesis of the lemma of Ozsváth and Szabó.
-/

namespace FloerAnalysis.TriangleDetection

variable {R : Type*} [CommRing R] [CharP R 2]
  {A B C A' B' C' : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
  [AddCommGroup C'] [Module R C']

section Basic

variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C} {dA' : A' →ₗ[R] A'}
  {dB' : B' →ₗ[R] B'}
  {f : A →ₗ[R] B} {g : B →ₗ[R] C} {h : C →ₗ[R] A'} {f' : A' →ₗ[R] B'}
  {HA : A →ₗ[R] C} {HB : B →ₗ[R] A'} {HC : C →ₗ[R] B'}

omit [CharP R 2] in
/-- The maps `ψ_B f` and `f' ψ_A` differ by the boundary of `H_C H_A` on cycles. -/
theorem psi_comm (hA : ∀ a, dC (HA a) + HA (dA a) = g (f a))
    (hC : ∀ c, dB' (HC c) + HC (dC c) = f' (h c)) {a : A} (ha : dA a = 0) :
    f' (h (HA a) + HB (f a)) = f' (HB (f a)) + HC (g (f a)) + dB' (HC (HA a)) := by
  have h1 : dC (HA a) = g (f a) := by simpa [ha] using hA a
  have h2 := hC (HA a)
  rw [h1] at h2
  rw [map_add, ← h2]
  module

/-- The correction term in the exactness argument: if `g b` is the boundary of `c`, then
`h c + H_B b` is a cycle whose image under `f'` is homologous to `ψ_B b`. -/
theorem correction (hh : ∀ c, dA' (h c) = h (dC c))
    (hB : ∀ b, dA' (HB b) + HB (dB b) = h (g b))
    (hC : ∀ c, dB' (HC c) + HC (dC c) = f' (h c)) {b : B} (hb : dB b = 0) {c : C}
    (hc : dC c = g b) :
    dA' (h c + HB b) = 0 ∧
      f' (h c + HB b) = f' (HB b) + HC (g b) + dB' (HC c) := by
  have h1 : dA' (HB b) = h (g b) := by simpa [hb] using hB b
  refine ⟨?_, ?_⟩
  · rw [map_add, hh, hc, h1]
    linear_combination (norm := module) (CharP.cast_eq_zero R 2) • h (g b)
  · have h2 := hC c
    rw [hc] at h2
    rw [map_add, ← h2]
    module

/-- **Exactness from the homotopies.**  A cycle `b` of `B` whose image in `C` is a boundary
differs by a boundary from the image of a cycle of `A`, if `ψ_A` is surjective on homology and
`ψ_B` is injective on homology. -/
theorem exact_at (hf : ∀ a, dB (f a) = f (dA a)) (hh : ∀ c, dA' (h c) = h (dC c))
    (hf' : ∀ a, dB' (f' a) = f' (dA' a))
    (hA : ∀ a, dC (HA a) + HA (dA a) = g (f a))
    (hB : ∀ b, dA' (HB b) + HB (dB b) = h (g b))
    (hC : ∀ c, dB' (HC c) + HC (dC c) = f' (h c))
    (surjA : ∀ a', dA' a' = 0 →
      ∃ a, dA a = 0 ∧ a' + (h (HA a) + HB (f a)) ∈ LinearMap.range dA')
    (injB : ∀ b, dB b = 0 → f' (HB b) + HC (g b) ∈ LinearMap.range dB' → b ∈ LinearMap.range dB)
    {b : B} (hb : dB b = 0) (hgb : g b ∈ LinearMap.range dC) :
    ∃ a, dA a = 0 ∧ b + f a ∈ LinearMap.range dB := by
  obtain ⟨c, hc⟩ := hgb
  obtain ⟨hcyc, himg⟩ := correction hh hB hC hb hc
  obtain ⟨a, ha, e, he⟩ := surjA _ hcyc
  refine ⟨a, ha, injB _ (by rw [map_add, hb, hf, ha, map_zero, add_zero])
    ⟨HC c + HC (HA a) + f' e, ?_⟩⟩
  have hcomm := psi_comm (HB := HB) hA hC ha
  have hfe : dB' (f' e) = f' (h c + HB b) + f' (h (HA a) + HB (f a)) := by
    rw [hf', he, map_add]
  rw [map_add, map_add, hfe, himg, hcomm]
  simp only [map_add]
  linear_combination (norm := module)
    (CharP.cast_eq_zero R 2) • (dB' (HC c) + dB' (HC (HA a)))

/-- Exactness at `B` of the homology sequence, for any maps of the homology modules that are
induced by `f` and `g`. -/
theorem exact_homology (hf : ∀ a, dB (f a) = f (dA a)) (hh : ∀ c, dA' (h c) = h (dC c))
    (hf' : ∀ a, dB' (f' a) = f' (dA' a))
    (hA : ∀ a, dC (HA a) + HA (dA a) = g (f a))
    (hB : ∀ b, dA' (HB b) + HB (dB b) = h (g b))
    (hC : ∀ c, dB' (HC c) + HC (dC c) = f' (h c))
    (surjA : ∀ a', dA' a' = 0 →
      ∃ a, dA a = 0 ∧ a' + (h (HA a) + HB (f a)) ∈ LinearMap.range dA')
    (injB : ∀ b, dB b = 0 → f' (HB b) + HC (g b) ∈ LinearMap.range dB' → b ∈ LinearMap.range dB)
    (F : (↥(LinearMap.ker dA) ⧸ (LinearMap.range dA).comap (LinearMap.ker dA).subtype) →ₗ[R]
      (↥(LinearMap.ker dB) ⧸ (LinearMap.range dB).comap (LinearMap.ker dB).subtype))
    (G : (↥(LinearMap.ker dB) ⧸ (LinearMap.range dB).comap (LinearMap.ker dB).subtype) →ₗ[R]
      (↥(LinearMap.ker dC) ⧸ (LinearMap.range dC).comap (LinearMap.ker dC).subtype))
    (hF : ∀ a : LinearMap.ker dA, ∃ hx : f a ∈ LinearMap.ker dB,
      F (Submodule.Quotient.mk a) = Submodule.Quotient.mk ⟨f a, hx⟩)
    (hG : ∀ b : LinearMap.ker dB, ∃ hx : g b ∈ LinearMap.ker dC,
      G (Submodule.Quotient.mk b) = Submodule.Quotient.mk ⟨g b, hx⟩) :
    Function.Exact F G := by
  intro x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨hx, hb⟩ := hG b
  constructor
  · intro h0
    rw [hb, Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨a, ha, e, he⟩ := exact_at hf hh hf' hA hB hC surjA injB b.2 h0
    obtain ⟨hy, hFa⟩ := hF ⟨a, ha⟩
    refine ⟨Submodule.Quotient.mk ⟨a, ha⟩, ?_⟩
    rw [hFa, Submodule.Quotient.eq]
    refine ⟨e, ?_⟩
    rw [he]
    simp only [Submodule.subtype_apply, AddSubgroupClass.coe_sub]
    linear_combination (norm := module) (CharP.cast_eq_zero R 2) • (b : B)
  · rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨hz, hFa⟩ := hF a
    obtain ⟨hw, hGfa⟩ := hG ⟨f a, hz⟩
    rw [← hy, hFa, hGfa, Submodule.Quotient.mk_eq_zero]
    exact ⟨HA a, by simpa [LinearMap.mem_ker.1 a.2] using hA a⟩

/-- The differential of the mapping cone of `f`: `(a, b) ↦ (d a, f a + d b)`. -/
def coneDifferential (dA : A →ₗ[R] A) (dB : B →ₗ[R] B) (f : A →ₗ[R] B) :
    A × B →ₗ[R] A × B :=
  (dA.comp (LinearMap.fst R A B)).prod
    (f.comp (LinearMap.fst R A B) + dB.comp (LinearMap.snd R A B))

omit [CharP R 2] in
/-- The value of the differential of the mapping cone. -/
@[simp]
theorem coneDifferential_apply (p : A × B) :
    coneDifferential dA dB f p = (dA p.1, f p.1 + dB p.2) :=
  rfl

/-- The map `(a, b) ↦ H_A a + g b` from the mapping cone of `f` to `C` is a chain map. -/
theorem cone_map (hg : ∀ b, dC (g b) = g (dB b))
    (hA : ∀ a, dC (HA a) + HA (dA a) = g (f a)) (p : A × B) :
    dC (HA p.1 + g p.2) = HA (dA p.1) + g (f p.1 + dB p.2) := by
  rw [map_add, map_add, hg, ← hA]
  linear_combination (norm := module) -(CharP.cast_eq_zero R 2) • HA (dA p.1)

/-- On a cycle `(a, b)` of the cone, `h (H_A a + g b)` is homologous to `ψ_A a`. -/
theorem h_cone_map (hB : ∀ b, dA' (HB b) + HB (dB b) = h (g b)) {a : A} {b : B}
    (hab : f a + dB b = 0) :
    h (HA a + g b) = h (HA a) + HB (f a) + dA' (HB b) := by
  have hdb : dB b = f a := by
    linear_combination (norm := module) hab - (CharP.cast_eq_zero R 2) • f a
  rw [map_add, ← hB, hdb]
  module

end Basic

section Cone

variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C} {dA' : A' →ₗ[R] A'}
  {dB' : B' →ₗ[R] B'} {dC' : C' →ₗ[R] C'}
  {f : A →ₗ[R] B} {g : B →ₗ[R] C} {h : C →ₗ[R] A'} {f' : A' →ₗ[R] B'} {g' : B' →ₗ[R] C'}
  {HA : A →ₗ[R] C} {HB : B →ₗ[R] A'} {HC : C →ₗ[R] B'} {HA' : A' →ₗ[R] C'}

/-- **The cone computes the third complex, injectivity.**  A cycle of the mapping cone of `f`
whose image `H_A a + g b` is a boundary of `C` is a boundary of the cone. -/
theorem cone_injective (hf : ∀ a, dB (f a) = f (dA a))
    (hh : ∀ c, dA' (h c) = h (dC c)) (hf' : ∀ a, dB' (f' a) = f' (dA' a))
    (hA : ∀ a, dC (HA a) + HA (dA a) = g (f a))
    (hB : ∀ b, dA' (HB b) + HB (dB b) = h (g b))
    (hC : ∀ c, dB' (HC c) + HC (dC c) = f' (h c))
    (surjA : ∀ a', dA' a' = 0 →
      ∃ a, dA a = 0 ∧ a' + (h (HA a) + HB (f a)) ∈ LinearMap.range dA')
    (injA : ∀ a, dA a = 0 → h (HA a) + HB (f a) ∈ LinearMap.range dA' → a ∈ LinearMap.range dA)
    (injB : ∀ b, dB b = 0 → f' (HB b) + HC (g b) ∈ LinearMap.range dB' → b ∈ LinearMap.range dB)
    {p : A × B} (hp : coneDifferential dA dB f p = 0)
    (him : HA p.1 + g p.2 ∈ LinearMap.range dC) :
    p ∈ LinearMap.range (coneDifferential dA dB f) := by
  obtain ⟨a, b⟩ := p
  simp only [coneDifferential_apply, Prod.mk_eq_zero] at hp
  obtain ⟨ha, hab⟩ := hp
  obtain ⟨c, hc⟩ := him
  have h1 := h_cone_map (HA := HA) hB hab
  obtain ⟨a1, ha1⟩ := injA a ha ⟨h c + HB b, by
    rw [map_add, hh, hc, h1]
    linear_combination (norm := module) (CharP.cast_eq_zero R 2) • dA' (HB b)⟩
  have hb' : dB (b + f a1) = 0 := by
    rw [map_add, hf, ha1]
    linear_combination (norm := module) hab
  obtain ⟨a2, ha2, e, he⟩ := exact_at hf hh hf' hA hB hC surjA injB hb' ⟨c + HA a1, by
    have h2 : dC (HA a1) + HA a = g (f a1) := by rw [← ha1]; exact hA a1
    rw [map_add, hc, map_add, ← h2]
    module⟩
  refine ⟨(a1 + a2, e), ?_⟩
  simp only [coneDifferential_apply, map_add, ha1, ha2, he, add_zero, Prod.mk.injEq, true_and]
  linear_combination (norm := module) (CharP.cast_eq_zero R 2) • (f a1 + f a2)

/-- **The cone computes the third complex, surjectivity.**  Every cycle of `C` differs by a
boundary from the image `H_A a + g b` of a cycle of the mapping cone of `f`. -/
theorem cone_surjective (hf : ∀ a, dB (f a) = f (dA a)) (hg : ∀ b, dC (g b) = g (dB b))
    (hh : ∀ c, dA' (h c) = h (dC c)) (hf' : ∀ a, dB' (f' a) = f' (dA' a))
    (hg' : ∀ b, dC' (g' b) = g' (dB' b))
    (hA : ∀ a, dC (HA a) + HA (dA a) = g (f a))
    (hB : ∀ b, dA' (HB b) + HB (dB b) = h (g b))
    (hC : ∀ c, dB' (HC c) + HC (dC c) = f' (h c))
    (hA' : ∀ a, dC' (HA' a) + HA' (dA' a) = g' (f' a))
    (surjA : ∀ a', dA' a' = 0 →
      ∃ a, dA a = 0 ∧ a' + (h (HA a) + HB (f a)) ∈ LinearMap.range dA')
    (surjB : ∀ b', dB' b' = 0 →
      ∃ b, dB b = 0 ∧ b' + (f' (HB b) + HC (g b)) ∈ LinearMap.range dB')
    (injB : ∀ b, dB b = 0 → f' (HB b) + HC (g b) ∈ LinearMap.range dB' → b ∈ LinearMap.range dB)
    (injC : ∀ c, dC c = 0 → g' (HC c) + HA' (h c) ∈ LinearMap.range dC' → c ∈ LinearMap.range dC)
    {c : C} (hc : dC c = 0) :
    ∃ p, coneDifferential dA dB f p = 0 ∧ c + (HA p.1 + g p.2) ∈ LinearMap.range dC := by
  obtain ⟨a, ha, e, he⟩ := surjA (h c) (by rw [hh, hc, map_zero])
  have hcomm := psi_comm (HB := HB) hA hC ha
  have hfhc : dB' (HC c) = f' (h c) := by simpa [hc] using hC c
  have hfe : dB' (f' e) = f' (h c) + f' (h (HA a) + HB (f a)) := by rw [hf', he, map_add]
  obtain ⟨b, hb⟩ := injB (f a) (by rw [hf, ha, map_zero])
    ⟨f' e + HC c + HC (HA a), by
      rw [map_add, map_add, hfe, hcomm, hfhc]
      linear_combination (norm := module)
        (CharP.cast_eq_zero R 2) • (f' (h c) + dB' (HC (HA a)))⟩
  have hab : f a + dB b = 0 := by
    rw [hb]
    linear_combination (norm := module) (CharP.cast_eq_zero R 2) • f a
  have h1 := h_cone_map (HA := HA) hB hab
  have hm := cone_map hg hA (a, b)
  simp only [ha, map_zero, hab, add_zero] at hm
  obtain ⟨b0, hb0, c0, hc0⟩ := exact_at hg hf' hg' hB hC hA' surjB injC
    (b := c + (HA a + g b)) (by rw [map_add, hc, hm, add_zero])
    ⟨e + HB b, by
      rw [map_add, he, map_add h c, h1]
      module⟩
  refine ⟨(a, b + b0), ?_, c0, ?_⟩
  · simp [ha, hb0, hab]
  · rw [hc0, map_add g b b0]
    module

end Cone

end FloerAnalysis.TriangleDetection
