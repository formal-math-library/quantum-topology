/-
The classes of a finger model in terms of those of the smaller diagram.
-/
import Canon.Lemmas.FloerAnalysis.BP.ClassCalculus
import Canon.Lemmas.FloerAnalysis.BP.PairDomain

/-!
# Classes in a finger model

In a finger model the half moon and the finger are bigons from `x₀` to `y₀` and the lens is one
back.  With these three classes every class between generators of the larger diagram is a class of
the smaller one with the common point appended, up to multiples of the three; so its index is
known from that of the smaller class and the three multiples.

## Main definitions

* `FloerAnalysis.BP.PairData.IsFingerModel`: a finger model with its three bigons.
* `FloerAnalysis.BP.IndexDeterminedByDomain`: the index of a class is that of its domain.
* `FloerAnalysis.BP.height`: one at `x₀`, zero elsewhere.

## Main results

* `FloerAnalysis.BP.PairData.IsFingerModel.hasClass_append`: classes go up.
* `FloerAnalysis.BP.PairData.IsFingerModel.exists_smaller_class`: classes come down.
-/

open Set Filter Topology Manifold3 HeegaardFloer

noncomputable section

namespace FloerAnalysis.BP

/-- The Maslov index of a class is determined by the domain of the class and its ends. -/
def IndexDeterminedByDomain (E : PointedDiagram) : Prop :=
  ∀ (x y : E.Generator) (f : E.Surface → ℤ) (μ μ' : ℤ),
    HasClass E (x : SymmetricProductSpace E.Surface E.d) y f μ →
      HasClass E (x : SymmetricProductSpace E.Surface E.d) y f μ' → μ = μ'

open Classical in
/-- One at the point `x₀`, zero at every other. -/
def height {S : Type*} (x₀ u : S) : ℤ :=
  if u = x₀ then 1 else 0

namespace PairData

variable {D : PointedDiagram} (P : PairData D)

/-- A finger model: the pair has exactly the two common points `x₀`, `y₀`; the half moon `H` is
connected and off the old circles, the lens `L` holds the new basepoint, no region of the smaller
diagram is swallowed by the finger `V`, and for every old generator the half moon and the finger
are classes of index one from `x₀` to `y₀`, the lens one of index one back. -/
structure IsFingerModel (H V L : Set D.Surface) (j : Fin D.k) (x₀ y₀ : D.Surface) : Prop
    extends P.IsFinger H V j where
  /-- There are two common points. -/
  range_inter : range P.a ∩ range P.b = {x₀, y₀}
  /-- They differ. -/
  ne : x₀ ≠ y₀
  /-- The half moon is connected. -/
  half_isPreconnected : IsPreconnected H
  /-- The half moon is off the old circles. -/
  half_disjoint : Disjoint H (old (D := D))
  /-- The new basepoint is in the lens. -/
  p_mem : P.p ∈ L
  /-- The old basepoints are not. -/
  w_notMem_lens : ∀ m, D.w m ∉ L
  /-- The lens is neither the half moon nor the finger. -/
  lens_disjoint : Disjoint L (H ∪ V)
  /-- Every region of the smaller diagram has points outside the half moon and the finger. -/
  exists_outside : ∀ x ∉ old (D := D), x ∈ V →
    ∃ y ∈ connectedComponentIn (old (D := D))ᶜ x,
      y ∉ circleSet P.addPair.lower ∪ circleSet P.addPair.upper ∧ y ∉ H ∪ V
  /-- The half moon is a bigon from `x₀` to `y₀`. -/
  half : ∀ t : D.Generator, HasClass P.addPair
    (appendPoint ((t : SymmetricProductSpace D.Surface D.d), x₀))
    (appendPoint ((t : SymmetricProductSpace D.Surface D.d), y₀)) (H.indicator 1) 1
  /-- The finger is a bigon from `x₀` to `y₀`. -/
  finger : ∀ t : D.Generator, HasClass P.addPair
    (appendPoint ((t : SymmetricProductSpace D.Surface D.d), x₀))
    (appendPoint ((t : SymmetricProductSpace D.Surface D.d), y₀)) (V.indicator 1) 1
  /-- The lens is a bigon from `y₀` to `x₀`. -/
  lens : ∀ t : D.Generator, HasClass P.addPair
    (appendPoint ((t : SymmetricProductSpace D.Surface D.d), y₀))
    (appendPoint ((t : SymmetricProductSpace D.Surface D.d), x₀)) (L.indicator 1) 1

variable {P} {H V L : Set D.Surface} {j : Fin D.k} {x₀ y₀ : D.Surface}

/-- An old generator with a common point appended is a common point of the larger tori. -/
theorem mem_tori (t : D.Generator) {u : D.Surface} (hu : u ∈ range P.a ∩ range P.b) :
    appendPoint ((t : SymmetricProductSpace D.Surface D.d), u) ∈
      torus (range ∘ P.addPair.lower) ∩ torus (range ∘ P.addPair.upper) :=
  ⟨P.appendPoint_mem_lower hu.1 t.2.1, P.appendPoint_mem_upper hu.2 t.2.2⟩

/-- **Classes go up.**  With the point `u` appended the index grows by twice the value at `u`. -/
theorem IsFingerModel.hasClass_append (_h : P.IsFingerModel H V L j x₀ y₀) {t t' : D.Generator}
    {u : D.Surface} (hu : u ∈ range P.a ∩ range P.b) {g : D.Surface → ℤ} {μ : ℤ}
    (hg : HasClass D (t : SymmetricProductSpace D.Surface D.d) t' g μ) :
    HasClass P.addPair (appendPoint ((t : SymmetricProductSpace D.Surface D.d), u))
      (appendPoint ((t' : SymmetricProductSpace D.Surface D.d), u)) g (μ + 2 * g u) := by
  obtain ⟨φ, hφ, hμ⟩ := hg
  have huO : u ∉ old (D := D) := disjoint_left.1 P.disjoint_new.1 hu.1
  exact ⟨P.liftClass ⟨u, hu⟩ φ, P.isDomain_liftClass hφ,
    P.isMaslovIndex_liftClass ⟨u, hu⟩ t.2 t'.2 hμ ((hφ u huO (g u)).2 rfl)⟩

/-- The two common points. -/
theorem IsFingerModel.mem_inter (h : P.IsFingerModel H V L j x₀ y₀) :
    x₀ ∈ range P.a ∩ range P.b ∧ y₀ ∈ range P.a ∩ range P.b := by
  rw [h.range_inter]
  exact ⟨Or.inl rfl, Or.inr rfl⟩

/-- The height of the two common points. -/
theorem IsFingerModel.height_eq (h : P.IsFingerModel H V L j x₀ y₀) :
    height x₀ x₀ = 1 ∧ height x₀ y₀ = 0 :=
  ⟨if_pos rfl, if_neg h.ne.symm⟩

/-- From one new point to another there is a multiple of the half moon. -/
theorem IsFingerModel.hasClass_change (h : P.IsFingerModel H V L j x₀ y₀) (t : D.Generator)
    {u v : D.Surface} (hu : u ∈ range P.a ∩ range P.b) (hv : v ∈ range P.a ∩ range P.b) :
    HasClass P.addPair (appendPoint ((t : SymmetricProductSpace D.Surface D.d), v))
      (appendPoint ((t : SymmetricProductSpace D.Surface D.d), u))
      ((height x₀ v - height x₀ u) • H.indicator 1) (height x₀ v - height x₀ u) := by
  obtain ⟨hx, hy⟩ := h.mem_inter
  obtain ⟨e1, e0⟩ := h.height_eq
  have hb := h.half t
  have hs := hb.symm (mem_tori t hx) (mem_tori t hy)
  rw [h.range_inter] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp only [e1, e0, sub_self, zero_smul,
    sub_zero, one_smul, zero_sub, neg_smul]
  · exact HasClass.refl (mem_tori t hx) ⟨_, _, hb⟩ (mem_tori t hy)
  · exact hs
  · exact hb
  · exact HasClass.refl (mem_tori t hy) ⟨_, _, hs⟩ (mem_tori t hx)

/-- At each new point the half moon with the lens is a loop of index two and the half moon less
the finger one of index zero. -/
theorem IsFingerModel.hasClass_loops (h : P.IsFingerModel H V L j x₀ y₀) (t : D.Generator)
    {u : D.Surface} (hu : u ∈ range P.a ∩ range P.b) :
    HasClass P.addPair (appendPoint ((t : SymmetricProductSpace D.Surface D.d), u))
        (appendPoint ((t : SymmetricProductSpace D.Surface D.d), u))
        (L.indicator 1 + H.indicator 1) 2 ∧
      HasClass P.addPair (appendPoint ((t : SymmetricProductSpace D.Surface D.d), u))
        (appendPoint ((t : SymmetricProductSpace D.Surface D.d), u))
        (fingerDomain H V) 0 := by
  obtain ⟨hx, hy⟩ := h.mem_inter
  have mx := mem_tori (P := P) t hx
  have my := mem_tori (P := P) t hy
  have hv := (h.finger t).symm mx my
  rw [h.range_inter] at hu
  rcases hu with rfl | rfl
  · refine ⟨?_, ?_⟩
    · convert (h.half t).trans mx my mx (h.lens t) using 1 <;> norm_num [add_comm]
    · convert (h.half t).trans mx my mx hv using 1 <;> norm_num [fingerDomain, sub_eq_add_neg]
  · refine ⟨?_, ?_⟩
    · exact (h.lens t).trans my mx my (h.half t)
    · convert hv.trans my mx my (h.half t) using 1 <;> norm_num [fingerDomain, sub_eq_neg_add]

/-- **Classes come down.**  A class between generators of the larger diagram is one of the
smaller, with multiples of the three bigons. -/
theorem IsFingerModel.exists_smaller_class (h : P.IsFingerModel H V L j x₀ y₀)
    (hd2 : 2 ≤ D.d) (hdet : IndexDeterminedByDomain P.addPair) {t t' : D.Generator}
    {u v : D.Surface} (hu : u ∈ range P.a ∩ range P.b) (hv : v ∈ range P.a ∩ range P.b)
    {f : D.Surface → ℤ} {μ : ℤ}
    (hf : HasClass P.addPair (appendPoint ((t : SymmetricProductSpace D.Surface D.d), u))
      (appendPoint ((t' : SymmetricProductSpace D.Surface D.d), v)) f μ) :
    ∃ (g : D.Surface → ℤ) (ν m : ℤ),
      HasClass D (t : SymmetricProductSpace D.Surface D.d) t' g ν ∧
        (∀ x ∉ old (D := D), ∀ᶠ y in 𝓝 x, g y = g x) ∧ g u = f (D.w j) ∧
        (∀ x ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper),
          f x = g x + m * fingerDomain H V x +
            (f P.p - f (D.w j)) * (L.indicator 1 + H.indicator 1 : D.Surface → ℤ) x +
            (height x₀ u - height x₀ v) * H.indicator 1 x) ∧
        μ = ν + 2 * f (D.w j) + (height x₀ u - height x₀ v) + 2 * (f P.p - f (D.w j)) := by
  set ℓ := f P.p - f (D.w j) with hℓ
  set δ := height x₀ u - height x₀ v with hδ
  have mu := mem_tori (P := P) t hu
  have mv := mem_tori (P := P) t' hv
  have mu' := mem_tori (P := P) t' hu
  obtain ⟨hA, hχ⟩ := h.hasClass_loops t' hu
  have h₁ := (hf.trans mu mv mu' (h.hasClass_change t' hu hv)).trans mu mu' mu' (hA.zsmul mu' (-ℓ))
  obtain ⟨ψ, hψ, -⟩ := id h₁
  have hpH : P.p ∉ H := fun hp => h.p_notMem (Or.inl hp)
  have hjH : D.w j ∉ H := fun hp => h.w_notMem j (Or.inl hp)
  obtain ⟨φ, g, m, hφ, hgu, hgc, heq⟩ := h.exists_domain_eq hd2 t t' ⟨u, hu⟩ hψ (c := f (D.w j))
    (by simp [hpH, h.p_mem, hℓ]) (by simp [hjH, h.w_notMem_lens j])
  obtain ⟨g', ν, hg', hν⟩ := exists_hasClass φ
  have hclass : HasClass D (t : SymmetricProductSpace D.Surface D.d) t' g ν := ⟨φ, hφ, hν⟩
  refine ⟨g, ν, m, hclass, hgc, hgu, fun x hx => ?_, ?_⟩
  · have := heq x hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination this
  · have h₂ := (h.hasClass_append hu hclass).trans mu mu' mu' (hχ.zsmul mu' m)
    have h₃ := h₂.congr (g := f + (height x₀ v - height x₀ u) • H.indicator 1 +
      (-ℓ) • (L.indicator 1 + H.indicator 1)) fun x hx => by
        have := heq x hx
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
        linear_combination -this
    have hkey := hdet ⟨_, mu⟩ ⟨_, mu'⟩ _ _ _ h₁ h₃
    rw [hgu] at hkey
    linarith

end PairData

end FloerAnalysis.BP
