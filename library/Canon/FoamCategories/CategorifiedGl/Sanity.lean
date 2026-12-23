/-
Tests for the categorified quantum group of `gl_m`.
-/
import Canon.FoamCategories.CategorifiedGl
import Canon.KacMoody.QMatrix
import Canon.KacMoody.StandardDatum
import Canon.KacMoody.TwoCategory.Sanity
import Canon.Lemmas.FoamCategories.GlBubbleUnique
import Canon.Lemmas.FoamCategories.GlTwoDegrees
import Canon.Lemmas.FoamCategories.GlTwoModel
import Canon.Lemmas.KacMoody.SameColour

/-!
# Tests for the categorified quantum group of `gl_m`

* The scalars `glScalar`, the entries of `glQ` and the signs `glBubble` at explicit nodes and
  weights; `glQ` is a matrix of the kind of Rouquier and differs from that of Khovanov and Lauda.
* `glBubble` is, on the root lattice, the only choice that changes by the scalars and is `1` at
  `0`; fake bubbles of degree zero take it and its inverse as values.
* The compatible parameters are exactly those that change by the scalars, the constant `1` is not
  one of them, and any other one gives the same 2-category by rescaling cups and caps.
* The objects, the target weights of `E_i` and `F_i`, and the degrees of the generators and of
  the dots and crossings on downward strands.
* The dot has no degree but `2`, and bubbles of negative degree are zero.
* The structures of the two bundles, the direct sums in the completion, and the 1-morphisms
  keeping the sum of the coordinates, so that the copies of `sl_m` do not meet.
* The relations in the normalisation of Cautis and Lauda, with `η'` divided and `ε'` multiplied
  by `glBubble`: bubbles of degree zero are identities, the mixed double crossings are `t j i`,
  crossings are cyclic up to `t i j`, and two neighbouring colours `i`, `i + 1` cross twice to
  the difference of their dots.
* The 1-morphisms of the completion are all finite families of shifted words and its 2-morphisms
  all matrices of diagrams of the degrees `t - t'`; with the shifts negated the dot goes from
  `E{s}` to `E{s + 2}`.
* The 2-category of `gl_2` is not trivial: the vector representation sees `E` and its dot, and
  the dot is a non-zero 2-morphism between different shifts.
-/

namespace FoamCat.CategorifiedGlSanity

open KacMoody CategoryTheory Bicategory PresentedBicategory

variable (k : Type) [CommRing k] {m : ℕ}

/-- In `gl_4` the scalar is `-1` exactly from a node to the next one. -/
theorem glScalar_four :
    glScalar k 4 0 1 = -1 ∧ glScalar k 4 1 2 = -1 ∧ glScalar k 4 1 0 = 1 ∧
      glScalar k 4 2 1 = 1 ∧ glScalar k 4 0 2 = 1 ∧ glScalar k 4 2 0 = 1 ∧
      glScalar k 4 1 1 = 1 := by
  simp [glScalar]

/-- In `gl_4` the entries of `Q`: `v - u` from a node to the next, `u - v` back, `1` between
distant nodes and `0` on the diagonal. -/
theorem glQ_four :
    glQ k 4 0 1 = -MvPolynomial.X 0 + MvPolynomial.X 1 ∧
      glQ k 4 1 0 = MvPolynomial.X 0 - MvPolynomial.X 1 ∧ glQ k 4 0 2 = 1 ∧
      glQ k 4 2 2 = 0 := by
  simp [glQ, glScalar, sub_eq_add_neg]

/-- Exchanging the nodes exchanges the variables. -/
theorem glQ_swap (i j : Fin (m - 1)) :
    glQ k m j i = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (glQ k m i j) := by
  rcases eq_or_ne i j with rfl | hij
  · simp [glQ]
  by_cases h : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1
  · simp [glQ, hij, Ne.symm hij, h, h.symm, add_comm]
  · have h1 : ¬(j : ℕ) = i + 1 := fun e => h (Or.inl e)
    have h2 : ¬(i : ℕ) = j + 1 := fun e => h (Or.inr e)
    simp [glQ, glScalar, hij, Ne.symm hij, h1, h2]

/-- `glQ` is a matrix of the kind that Rouquier attaches to the Cartan matrix of type
`A_{m-1}`. -/
theorem isQMatrix_glQ : IsQMatrix (QuantumGroup.glCartan m).cartan (glQ k m) where
  isCartanMatrix :=
    ⟨(QuantumGroup.glCartan m).cartan_diag, (QuantumGroup.glCartan m).cartan_nonpos, fun i j => by
      have h := (QuantumGroup.glCartan m).symm i j
      simp only [QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA,
        QuantumGroup.CartanDatum.ofSymm] at h ⊢
      constructor <;> intro e <;> simp [e] at h <;> first | exact h | exact h.symm⟩
  diag i := by simp [glQ]
  symm := glQ_swap k
  isUnit_coeff i j hij := by rw [coeff_glQ k hij]; exact Units.isUnit _
  support i j hij p hp := by
    classical
    rw [MvPolynomial.mem_support_iff] at hp
    by_cases h : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1
    · have e : ∀ a b : Fin (m - 1), ((b : ℕ) = a + 1 ∨ (a : ℕ) = b + 1) →
          (-(QuantumGroup.glCartan m).cartan a b).toNat = 1 := fun a b hab => by
        rcases hab with hab | hab <;>
          simp [QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA,
            QuantumGroup.CartanDatum.ofSymm, CartanMatrix.A, Fin.ext_iff, hab]
      rw [e i j h, e j i h.symm]
      by_contra hc
      simp only [not_or] at hc
      simp [glQ, hij, h, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Ne.symm hc.1,
        Ne.symm hc.2.1] at hp
    · refine Or.inl ?_
      have e : (-(QuantumGroup.glCartan m).cartan i j).toNat = 0 := by
        simp only [not_or] at h
        simp [QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA,
          QuantumGroup.CartanDatum.ofSymm, CartanMatrix.A, Fin.ext_iff]
        have := Fin.val_ne_of_ne hij
        split_ifs <;> omega
      by_contra hc
      simp [glQ, hij, h, MvPolynomial.coeff_C] at hp
      exact hc (by rw [e, Finsupp.single_zero]; exact hp.1.symm)

/-- Over the integers `glQ` is not the matrix of Khovanov and Lauda: their entries between
neighbours are sums of the dots. -/
theorem glQ_ne_standardDatum :
    glQ ℤ 3 ≠ standardDatum ℤ (QuantumGroup.glCartan 3) := fun h => by
  have h1 := congrArg (fun p => MvPolynomial.coeff (Finsupp.single 0 1) p)
    (congrFun (congrFun h 0) 1)
  have h2 := coeff_single_standardDatum (QuantumGroup.glCartan 3) ℤ (i := 0) (j := 1) (by decide)
  have h3 := coeff_glQ ℤ (m := 3) (i := 0) (j := 1) (by decide)
  have e : (-(QuantumGroup.glCartan 3).cartan 0 1).toNat = 1 := by decide
  rw [e] at h2 h3
  simp only [h2, h3] at h1
  simp [glScalar] at h1

/-- The signs at explicit weights of `gl_3`: the exponent at the node `i` runs over the first
`i + 2` coordinates. -/
theorem glBubble_three :
    glBubble k 3 ![1, 0, 0] 0 = -1 ∧ glBubble k 3 ![0, 1, 0] 0 = -1 ∧
      glBubble k 3 ![0, 0, 1] 0 = 1 ∧ glBubble k 3 ![0, 0, 1] 1 = -1 := by
  simp [glBubble, Finset.sum_filter, Fin.sum_univ_three]

/-- What the scalars determine, whatever the value at one weight of each coset: in `gl_3` the sign
at the node `0` is reversed along `α 1`, the sign at the node `1` is unchanged along `α 0`, and
that at a node along its own root as well. -/
theorem glBubble_root_three (lam : Fin 3 → ℤ) :
    glBubble k 3 (lam + ![0, 1, -1]) 0 = -glBubble k 3 lam 0 ∧
      glBubble k 3 (lam + ![1, -1, 0]) 1 = glBubble k 3 lam 1 ∧
      glBubble k 3 (lam + ![1, -1, 0]) 0 = glBubble k 3 lam 0 := by
  have h0 := glBubble_add_root k (m := 3) lam 0 1
  have h1 := glBubble_add_root k (m := 3) lam 1 0
  have h2 := glBubble_add_root k (m := 3) lam 0 0
  rw [show (QuantumGroup.ReductiveDatum.gl 3).root 1 = ![0, 1, -1] by
    funext a; fin_cases a <;> rfl] at h0
  rw [show (QuantumGroup.ReductiveDatum.gl 3).root 0 = ![1, -1, 0] by
    funext a; fin_cases a <;> rfl] at h1 h2
  exact ⟨h0.trans (by simp [glScalar]), h1.trans (by simp [glScalar]),
    h2.trans (by simp [glScalar])⟩

/-- At the weight `0` every sign is `1`, so an empty weight needs no rescaling. -/
theorem glBubble_zero_weight (i : Fin (m - 1)) : glBubble k m 0 i = 1 :=
  glBubble_zero i

/-- On the root lattice `glBubble` is the only choice that changes along each simple root by the
scalar of Cautis and Lauda and is `1` at `0`. -/
theorem glBubble_unique {c : (Fin m → ℤ) → Fin (m - 1) → kˣ}
    (hc : ∀ lam i j, c (lam + (QuantumGroup.ReductiveDatum.gl m).root j) i =
      glScalar k m i j * c lam i) (h0 : ∀ i, c 0 i = 1) {v : Fin m → ℤ}
    (hv : v ∈ AddSubgroup.closure (Set.range (QuantumGroup.ReductiveDatum.gl m).root))
    (i : Fin (m - 1)) : c v i = glBubble k m v i :=
  eq_glBubble_of_mem_rootLattice hc h0 hv i

/-- The simple root `α i` is `e_i - e_{i+1}` and pairs with the coroots to the Cartan matrix. -/
theorem root_three :
    (QuantumGroup.ReductiveDatum.gl 3).root 0 = ![1, -1, 0] ∧
      (QuantumGroup.ReductiveDatum.gl 3).root 1 = ![0, 1, -1] := by
  refine ⟨?_, ?_⟩ <;> funext a <;> fin_cases a <;> rfl

/-- The objects are the weights of `gl_m`. -/
theorem obj_bijective : Function.Bijective (KacMoody.U.obj k (QuantumGroup.ReductiveDatum.gl m).root
    (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)) :=
  KacMoody.Sanity.U_obj_bijective k _ _ _ _

/-- The simple coroot `i` takes a weight to the difference of its coordinates `i`, `i + 1`. -/
theorem coroot_three :
    (QuantumGroup.ReductiveDatum.gl 3).coroot 0 ![5, 2, 7] = 3 ∧
      (QuantumGroup.ReductiveDatum.gl 3).coroot 1 ![5, 2, 7] = -5 := by
  simp [QuantumGroup.ReductiveDatum.gl]

/-- The bicategories of the two bundles are that of the diagrams and that of the formal sums of
shifted 1-morphisms. -/
theorem str_bicategory :
    (CategorifiedGl.Diagrams k m).str.bicategory = KacMoody.U.bicategory k
        (QuantumGroup.ReductiveDatum.gl m).root (QuantumGroup.ReductiveDatum.gl m).coroot
        (glQ k m) (glBubble k m) ∧
      (CategorifiedGl k m).str.bicategory =
        Shifted.instBicategoryFormalSums (CategorifiedGl.Diagrams k m) :=
  ⟨rfl, rfl⟩

/-- The categories of 1-morphisms of the additive 2-category have finite direct sums. -/
theorem sums_hasFiniteBiproducts (a b : CategorifiedGl k m) :
    Limits.HasFiniteBiproducts (a ⟶ b) :=
  inferInstance

/-- A word in `E_i` and `F_i` keeps the sum of the coordinates of a weight: the copies of
`sl_m` for different sums do not meet. -/
theorem sum_wordAct (w : List (Letter (Fin (m - 1)))) (lam : Fin m → ℤ) :
    ∑ a, wordAct (act (QuantumGroup.ReductiveDatum.gl m).root) w lam a = ∑ a, lam a := by
  induction w generalizing lam with
  | nil => simp
  | cons l w ih =>
    rw [wordAct_cons, ← ih lam]
    simp [act, QuantumGroup.ReductiveDatum.gl, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Every finite family of words from `λ` to `μ` with shifts is a 1-morphism of the completion,
with these summands. -/
theorem sums_exists (lam mu : Fin m → ℤ) {J : Type} [Fintype J]
    (w : J → List (Letter (Fin (m - 1))))
    (hw : ∀ j, wordAct (act (QuantumGroup.ReductiveDatum.gl m).root) (w j) lam = mu) (t : J → ℤ) :
    let a : CategorifiedGl k m := FormalSums.of ⟨U.obj k
      (QuantumGroup.ReductiveDatum.gl m).root (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
      (glBubble k m) lam⟩
    let b : CategorifiedGl k m := FormalSums.of ⟨U.obj k
      (QuantumGroup.ReductiveDatum.gl m).root (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
      (glBubble k m) mu⟩
    ∃ F : a ⟶ b, ∃ e : F.ι ≃ J, ∀ p, (F.X p).1.1 = w (e p) ∧ (F.X p).2 = t (e p) := by
  intro a b
  exact ⟨⟨J, fun j => Shifted.Hom.mk (homMk (w j) (hw j)) (t j)⟩, Equiv.refl _,
    fun _ => ⟨rfl, rfl⟩⟩

/-- A 2-morphism of the completion is exactly a matrix of diagrams whose entry from a summand
with shift `t` to one with shift `t'` has degree `t - t'`. -/
theorem sums_two_morphisms {a b : CategorifiedGl k m} (F G : a ⟶ b) :
    (∀ (η : F ⟶ G) p q, (η p q).1 ∈
        Grading.deg (F.X p).1 (G.X q).1 ((F.X p).2 - (G.X q).2)) ∧
      ∀ x : ∀ p q, (F.X p).1 ⟶ (G.X q).1,
        (∀ p q, x p q ∈ Grading.deg (F.X p).1 (G.X q).1 ((F.X p).2 - (G.X q).2)) →
          ∃! η : F ⟶ G, ∀ p q, (η p q).1 = x p q :=
  ⟨fun η p q => (η p q).2, fun x hx => ⟨fun p q => ⟨x p q, hx p q⟩, fun _ _ => rfl,
    fun η hη => funext fun p => funext fun q => Subtype.ext (hη p q)⟩⟩

/-- The shifts are seen by the 2-morphisms: there are two 1-morphisms of `gl_0` with non-trivial
endomorphisms and no non-zero 2-morphism from one to the other. -/
theorem shifts_distinct [Nontrivial k] (a : CategorifiedGl k 0) :
    ∃ X Y : a ⟶ a, Nontrivial (X ⟶ X) ∧ Nontrivial (Y ⟶ Y) ∧ Subsingleton (X ⟶ Y) := by
  let a₀ : U k (QuantumGroup.ReductiveDatum.gl 0).root (QuantumGroup.ReductiveDatum.gl 0).coroot
      (glQ k 0) (glBubble k 0) :=
    Shifted.as (FormalSums.as (C := Shifted (CategorifiedGl.Diagrams k 0).α) a)
  let X (t : ℤ) : a ⟶ a := Shifted.oneSum (Shifted.Hom.mk (𝟙 a₀) t)
  have hno (b : Fin 0 → ℤ) (x y : List (Letter (Fin (0 - 1))))
      (ρ : PreCell k (Letter (Fin (0 - 1))) (Gen (Fin (0 - 1)) (Fin 0 → ℤ) _)) :
      ρ ∉ coreRel k (QuantumGroup.ReductiveDatum.gl 0).root (glQ k 0) b x y ∪ extendedRel k
        (QuantumGroup.ReductiveDatum.gl 0).root (QuantumGroup.ReductiveDatum.gl 0).coroot
        (glBubble k 0) b x y := by
    rintro (hρ | hρ) <;> simp only [coreRel, extendedRel, Set.mem_ofPred_eq] at hρ <;>
      simp [IsEmpty.exists_iff] at hρ
  have hne (t : ℤ) : Nontrivial (X t ⟶ X t) := by
    let ψ := character (S := Set.univ) (val := fun _ => (1 : k))
      (fun b x y ρ hρ _ _ _ => (hno b x y ρ hρ).elim) (a := a₀) (b := a₀)
    let Y := (X t).X ⟨⟩
    let χ : (Y ⟶ Y) → k := fun η => ψ Y.1 Y.1 η.1
    have hadd (η θ : Y ⟶ Y) : χ (η + θ) = χ η + χ θ := map_add (ψ Y.1 Y.1) η.1 θ.1
    refine nontrivial_iff.2 ⟨𝟙 (X t), fun _ _ => 0, fun e => ?_⟩
    have e' : 𝟙 Y = 0 := (Mat_.id_apply_self (X t) ⟨⟩).symm.trans (congrFun (congrFun e ⟨⟩) ⟨⟩)
    have h0 := hadd 0 0
    rw [add_zero, ← e', show χ (𝟙 Y) = 1 from character_id _ (supported_univ _ _)] at h0
    exact one_ne_zero (add_eq_left.1 h0.symm)
  refine ⟨X 0, X 1, hne 0, hne 1, ⟨fun η θ => funext fun p => funext fun q => Subtype.ext ?_⟩⟩
  have hz : ∀ φ : X 0 ⟶ X 1, (φ p q).1 = 0 := fun φ => by
    obtain ⟨mc, hm, hd, hmk⟩ := (mem_grading_deg_iff _ fun b x y ρ hρ _ =>
      (hno b x y ρ hρ).elim).1 (φ p q).2
    have hbot : mc = 0 := by
      rw [← Submodule.mem_bot k]
      refine Submodule.span_le.2 ?_ hd
      rintro _ ⟨d, hlen, rfl⟩
      rcases d with _ | ⟨⟨_, g, _⟩, _⟩
      · simp [X] at hlen
      · exfalso
        rcases g with ⟨i, _⟩ | ⟨i, _, _⟩ | ⟨i, _⟩ | ⟨i, _⟩ | ⟨i, _⟩ | ⟨i, _⟩ <;> exact i.elim0
    rw [← hmk]
    subst hbot
    rfl
  rw [hz η, hz θ]

section Relations

/-- The simple roots of `gl_m`. -/
abbrev α (m : ℕ) : Fin (m - 1) → Fin m → ℤ := (QuantumGroup.ReductiveDatum.gl m).root

/-- The simple coroots of `gl_m`. -/
abbrev h (m : ℕ) : Fin (m - 1) → (Fin m → ℤ) →+ ℤ := (QuantumGroup.ReductiveDatum.gl m).coroot

variable (i j : Fin (m - 1)) (lam : Fin m → ℤ)

/-- A dot has degree `2`, and a crossing of `i` and `j` degree `-(α_i, α_j)`. -/
theorem dot_cross_mem_deg :
    U.dot k (α m) (h m) (glQ k m) (glBubble k m) i lam ∈ (CategorifiedGl.grading k).deg _ _ 2 ∧
      U.cross k (α m) (h m) (glQ k m) (glBubble k m) i j lam ∈
        (CategorifiedGl.grading k).deg _ _ (-(CartanMatrix.A (m - 1) i j)) := by
  have h' := KacMoody.Sanity.U_dot_cross_mem_deg k (α m) (h m) (glQ k m) (glBubble k m)
    (QuantumGroup.glCartan m) (fun a b => (QuantumGroup.ReductiveDatum.gl m).coroot_root a b)
    (fun a => by simp [glQ]) (glQ_isWeightedHomogeneous k) i j lam
  simpa [QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm,
    CategorifiedGl.grading] using h'

/-- The cups and caps have the degrees `1 + (λ_i - λ_{i+1})` and `1 - (λ_i - λ_{i+1})`. -/
theorem unit_counit_mem_deg :
    U.unit k (α m) (h m) (glQ k m) (glBubble k m) i lam ∈
        (CategorifiedGl.grading k).deg _ _ (1 + h m i lam) ∧
      U.lunit k (α m) (h m) (glQ k m) (glBubble k m) i lam ∈
        (CategorifiedGl.grading k).deg _ _ (1 - h m i lam) := by
  have h₁ := KacMoody.Sanity.U_unit_lcounit_mem_deg k (α m) (h m) (glQ k m) (glBubble k m)
    (QuantumGroup.glCartan m) (fun a b => (QuantumGroup.ReductiveDatum.gl m).coroot_root a b)
    (fun a => by simp [glQ]) (glQ_isWeightedHomogeneous k) i lam
  have h₂ := KacMoody.Sanity.U_counit_lunit_mem_deg k (α m) (h m) (glQ k m) (glBubble k m)
    (QuantumGroup.glCartan m) (fun a b => (QuantumGroup.ReductiveDatum.gl m).coroot_root a b)
    (fun a => by simp [glQ]) (glQ_isWeightedHomogeneous k) i lam
  simpa [QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm,
    CategorifiedGl.grading] using And.intro h₁.1 h₂.2

/-- The caps have the degrees `1 + (λ_i - λ_{i+1})` and `1 - (λ_i - λ_{i+1})`. -/
theorem cap_mem_deg :
    U.lcounit k (α m) (h m) (glQ k m) (glBubble k m) i lam ∈
        (CategorifiedGl.grading k).deg _ _ (1 + h m i lam) ∧
      U.counit k (α m) (h m) (glQ k m) (glBubble k m) i lam ∈
        (CategorifiedGl.grading k).deg _ _ (1 - h m i lam) := by
  have h₁ := KacMoody.Sanity.U_unit_lcounit_mem_deg k (α m) (h m) (glQ k m) (glBubble k m)
    (QuantumGroup.glCartan m) (fun a b => (QuantumGroup.ReductiveDatum.gl m).coroot_root a b)
    (fun a => by simp [glQ]) (glQ_isWeightedHomogeneous k) i lam
  have h₂ := KacMoody.Sanity.U_counit_lunit_mem_deg k (α m) (h m) (glQ k m) (glBubble k m)
    (QuantumGroup.glCartan m) (fun a b => (QuantumGroup.ReductiveDatum.gl m).coroot_root a b)
    (fun a => by simp [glQ]) (glQ_isWeightedHomogeneous k) i lam
  simpa [QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm,
    CategorifiedGl.grading] using And.intro h₁.2 h₂.1

/-- The dot on a downward strand, the mate of the upward one by the unit and the counit, has
degree `2` as well. -/
theorem downDot_mem_deg :
    let X : PreCell k (Letter (Fin (m - 1))) (Gen (Fin (m - 1)) (Fin m → ℤ) _) :=
      gen k (α m) lam [] (Gen.unit i) [(-1, i)] *
        gen k (α m) lam [(-1, i)] (Gen.dot i) [(-1, i)] *
        gen k (α m) lam [(-1, i)] (Gen.counit i) []
    let f : (PresentedBicategory.mk lam : CategorifiedGl.Diagrams k m) ⟶
        PresentedBicategory.mk (wordAct (act (α m)) [(-1, i)] lam) := homMk [(-1, i)] rfl
    ∃ hX, cell f f X hX ∈ (CategorifiedGl.grading k).deg f f 2 := by
  intro X f
  refine ⟨mul_mem_cells (mul_mem_cells (gen_unit_mem_cells lam [] i [(-1, i)])
    (gen_dot_mem_cells lam [(-1, i)] i [(-1, i)])) (gen_counit_mem_cells lam [(-1, i)] i []),
    ?_⟩
  show _ ∈ (U.grading k (α m) (h m) (glQ k m) (glBubble k m) (QuantumGroup.glCartan m)
    (fun a b => (QuantumGroup.ReductiveDatum.gl m).coroot_root a b) (fun a => by simp [glQ])
    (glQ_isWeightedHomogeneous k)).deg f f 2
  refine mk_mem_grading_deg _ _ _ (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (mul_mem_homogeneousPart (gen_unit_mem_homogeneousPart _ _ _ lam [] i [(-1, i)])
        (gen_dot_mem_homogeneousPart _ _ _ lam [(-1, i)] i [(-1, i)]))
      (gen_counit_mem_homogeneousPart _ _ _ lam [(-1, i)] i [])) ?_)
  have e := (QuantumGroup.ReductiveDatum.gl m).coroot_root i i
  rw [show (QuantumGroup.ReductiveDatum.gl m).cartan = QuantumGroup.glCartan m from rfl,
    (QuantumGroup.glCartan m).cartan_diag] at e
  simp [act, QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA,
    QuantumGroup.CartanDatum.ofSymm, map_add, map_neg, e]
  ring

/-- The crossing of two downward strands, the mate of the upward one, has degree `-(α_i, α_j)`
as well. -/
theorem downCross_mem_deg :
    let X : PreCell k (Letter (Fin (m - 1))) (Gen (Fin (m - 1)) (Fin m → ℤ) _) :=
      gen k (α m) lam [] (Gen.unit j) [(-1, i), (-1, j)] *
        gen k (α m) lam [(-1, j)] (Gen.unit i) [(1, j), (-1, i), (-1, j)] *
        gen k (α m) lam [(-1, j), (-1, i)] (Gen.cross i j) [(-1, i), (-1, j)] *
        gen k (α m) lam [(-1, j), (-1, i), (1, j)] (Gen.counit i) [(-1, j)] *
        gen k (α m) lam [(-1, j), (-1, i)] (Gen.counit j) []
    let f : (PresentedBicategory.mk lam : CategorifiedGl.Diagrams k m) ⟶
        PresentedBicategory.mk (wordAct (act (α m)) [(-1, i), (-1, j)] lam) :=
      homMk [(-1, i), (-1, j)] rfl
    let g : (PresentedBicategory.mk lam : CategorifiedGl.Diagrams k m) ⟶
        PresentedBicategory.mk (wordAct (act (α m)) [(-1, i), (-1, j)] lam) :=
      homMk [(-1, j), (-1, i)] (by simp [wordAct, act]; abel)
    ∃ hX, cell f g X hX ∈ (CategorifiedGl.grading k).deg f g (-(CartanMatrix.A (m - 1) i j)) := by
  intro X f g
  refine ⟨mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells
      (gen_unit_mem_cells lam [] j [(-1, i), (-1, j)])
      (gen_unit_mem_cells lam [(-1, j)] i [(1, j), (-1, i), (-1, j)]))
      (gen_cross_mem_cells lam [(-1, j), (-1, i)] i j [(-1, i), (-1, j)]))
      (gen_counit_mem_cells lam [(-1, j), (-1, i), (1, j)] i [(-1, j)]))
      (gen_counit_mem_cells lam [(-1, j), (-1, i)] j []),
    ?_⟩
  show _ ∈ (U.grading k (α m) (h m) (glQ k m) (glBubble k m) (QuantumGroup.glCartan m)
    (fun a b => (QuantumGroup.ReductiveDatum.gl m).coroot_root a b) (fun a => by simp [glQ])
    (glQ_isWeightedHomogeneous k)).deg f g (-(CartanMatrix.A (m - 1) i j))
  refine mk_mem_grading_deg _ _ _ (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (mul_mem_homogeneousPart (mul_mem_homogeneousPart (mul_mem_homogeneousPart
        (gen_unit_mem_homogeneousPart _ _ _ lam [] j [(-1, i), (-1, j)])
        (gen_unit_mem_homogeneousPart _ _ _ lam [(-1, j)] i [(1, j), (-1, i), (-1, j)]))
        (gen_cross_mem_homogeneousPart _ _ _ lam [(-1, j), (-1, i)] i j [(-1, i), (-1, j)]))
        (gen_counit_mem_homogeneousPart _ _ _ lam [(-1, j), (-1, i), (1, j)] i [(-1, j)]))
      (gen_counit_mem_homogeneousPart _ _ _ lam [(-1, j), (-1, i)] j [])) ?_)
  have e₁ := (QuantumGroup.ReductiveDatum.gl m).coroot_root i i
  have e₂ := (QuantumGroup.ReductiveDatum.gl m).coroot_root i j
  have e₃ := (QuantumGroup.ReductiveDatum.gl m).coroot_root j i
  have e₄ := (QuantumGroup.ReductiveDatum.gl m).coroot_root j j
  have hA : CartanMatrix.A (m - 1) j i = CartanMatrix.A (m - 1) i j := by
    simp [CartanMatrix.A, or_comm, eq_comm (a := j)]
  rw [show (QuantumGroup.ReductiveDatum.gl m).cartan = QuantumGroup.glCartan m from rfl]
    at e₁ e₂ e₃ e₄
  simp [QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm,
    hA] at e₁ e₂ e₃ e₄
  simp [act, QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA,
    QuantumGroup.CartanDatum.ofSymm, map_add, map_neg, e₁, e₂, e₃, e₄]
  simp [CartanMatrix.A]
  ring

/-- A clockwise bubble of negative degree is zero, so the degrees of bubbles are not negative. -/
theorem bubbleCW_negative (r : ℕ) (hr : (r : ℤ) < h m i (lam + α m i) - 1) :
    KacMoody.Sanity.U_lunitTo k (α m) (h m) (glQ k m) (glBubble k m) i lam ≫
      U.F k (α m) (h m) (glQ k m) (glBubble k m) i (lam + α m i) lam
          (add_sub_cancel_right lam (α m i)) ◁
          (End.of (U.dot k (α m) (h m) (glQ k m) (glBubble k m) i lam) ^ r) ≫
        KacMoody.Sanity.U_counitTo k (α m) (h m) (glQ k m) (glBubble k m) i lam = 0 :=
  KacMoody.Sanity.U_lunit_comp_dot_pow_comp_counit_eq_zero k _ _ _ _ i lam r hr

/-- A counterclockwise bubble of negative degree is zero. -/
theorem bubbleCCW_negative (r : ℕ) (hr : (r : ℤ) < -h m i lam - 1) :
    U.unit k (α m) (h m) (glQ k m) (glBubble k m) i lam ≫
      (End.of (U.dot k (α m) (h m) (glQ k m) (glBubble k m) i lam) ^ r) ▷
          U.F k (α m) (h m) (glQ k m) (glBubble k m) i (lam + α m i) lam
              (add_sub_cancel_right lam (α m i)) ≫
        U.lcounit k (α m) (h m) (glQ k m) (glBubble k m) i lam = 0 :=
  KacMoody.Sanity.U_unit_comp_dot_pow_comp_lcounit_eq_zero k _ _ _ _ i lam r hr

/-- The fake bubbles of degree zero are `glBubble` and its inverse. -/
theorem fakeBubble_zero :
    (h m i lam ≤ 0 → cwBubble k (α m) (h m) (glBubble k m) lam i 0 =
        algebraMap k _ (glBubble k m lam i : k)) ∧
      (0 ≤ h m i lam → ccwBubble k (α m) (h m) (glBubble k m) lam i 0 =
        algebraMap k _ (((glBubble k m lam i)⁻¹ : kˣ) : k)) :=
  ⟨cwBubble_zero_of_nonpos k _ _ _ lam i, ccwBubble_zero_of_nonneg k _ _ _ lam i⟩

/-- In the graded additive 2-category the dot is a 2-morphism from `E_i 1_λ{t + 2}` to
`E_i 1_λ{t}`. -/
theorem exists_dot_sums (t : ℤ) :
    let e := U.E k (α m) (h m) (glQ k m) (glBubble k m) i lam (lam + α m i) rfl
    let a : CategorifiedGl k m :=
      FormalSums.of ⟨U.obj k (α m) (h m) (glQ k m) (glBubble k m) lam⟩
    let b : CategorifiedGl k m :=
      FormalSums.of ⟨U.obj k (α m) (h m) (glQ k m) (glBubble k m) (lam + α m i)⟩
    ∃ φ : (Shifted.oneSum (Shifted.shift e (t + 2)) : a ⟶ b) ⟶
        Shifted.oneSum (Shifted.shift e t),
      (φ ⟨⟩ ⟨⟩).1 = U.dot k (α m) (h m) (glQ k m) (glBubble k m) i lam := by
  intro e a b
  exact ⟨fun _ _ => ⟨U.dot k (α m) (h m) (glQ k m) (glBubble k m) i lam,
    Grading.mem_of_eq (show (2 : ℤ) = t + 2 - t by ring) (dot_cross_mem_deg k i i lam).1⟩, rfl⟩

/-- Read with `e{s}` for the pair `(e, -s)`, the dot goes from `E_i 1_λ{s}` to `E_i 1_λ{s + 2}`:
its degree is the shift at the codomain minus that at the domain. -/
theorem exists_dot_source (s : ℤ) :
    let e := U.E k (α m) (h m) (glQ k m) (glBubble k m) i lam (lam + α m i) rfl
    let a : CategorifiedGl k m :=
      FormalSums.of ⟨U.obj k (α m) (h m) (glQ k m) (glBubble k m) lam⟩
    let b : CategorifiedGl k m :=
      FormalSums.of ⟨U.obj k (α m) (h m) (glQ k m) (glBubble k m) (lam + α m i)⟩
    let braces : ℤ → (a ⟶ b) := fun t => Shifted.oneSum (Shifted.shift e (-t))
    ∃ φ : braces s ⟶ braces (s + 2),
      (φ ⟨⟩ ⟨⟩).1 = U.dot k (α m) (h m) (glQ k m) (glBubble k m) i lam := by
  intro e a b braces
  exact ⟨fun _ _ => ⟨U.dot k (α m) (h m) (glQ k m) (glBubble k m) i lam,
    Grading.mem_of_eq (show (2 : ℤ) = -s - -(s + 2) by ring) (dot_cross_mem_deg k i i lam).1⟩,
    rfl⟩

/-- The clockwise bubble of degree zero is the identity, with the cup `η'` divided by the sign
of its weight. -/
theorem bubbleCW_normalised (r : ℕ) (hr : (r : ℤ) = h m i (lam + α m i) - 1) :
    ((((glBubble k m (lam + α m i) i)⁻¹ : kˣ) : k) •
        KacMoody.Sanity.U_lunitTo k (α m) (h m) (glQ k m) (glBubble k m) i lam) ≫
      U.F k (α m) (h m) (glQ k m) (glBubble k m) i (lam + α m i) lam
          (add_sub_cancel_right lam (α m i)) ◁
          (End.of (U.dot k (α m) (h m) (glQ k m) (glBubble k m) i lam) ^ r) ≫
        KacMoody.Sanity.U_counitTo k (α m) (h m) (glQ k m) (glBubble k m) i lam = 𝟙 _ :=
  KacMoody.Sanity.U_inv_smul_lunit_comp_dot_pow_comp_counit k _ _ _ _ i lam r hr

/-- The counterclockwise bubble of degree zero is the identity, with the cap `ε'` multiplied by
the sign of its weight. -/
theorem bubbleCCW_normalised (r : ℕ) (hr : (r : ℤ) = -h m i lam - 1) :
    U.unit k (α m) (h m) (glQ k m) (glBubble k m) i lam ≫
      (End.of (U.dot k (α m) (h m) (glQ k m) (glBubble k m) i lam) ^ r) ▷
          U.F k (α m) (h m) (glQ k m) (glBubble k m) i (lam + α m i) lam
              (add_sub_cancel_right lam (α m i)) ≫
        ((glBubble k m lam i : k) • U.lcounit k (α m) (h m) (glQ k m) (glBubble k m) i lam) = 𝟙 _ :=
  KacMoody.Sanity.U_unit_comp_dot_pow_comp_smul_lcounit k _ _ _ _ i lam r hr

/-- With the normalised cup and cap the two double sideways crossings of different colours are
multiplication by `t j i`. -/
theorem mixed_normalised (hij : i ≠ j) :
    let s' : PreCell k (Letter (Fin (m - 1))) (Gen (Fin (m - 1)) (Fin m → ℤ) _) :=
      ((((glBubble k m lam j)⁻¹ : kˣ) : k) • gen k (α m) lam [(-1, j), (1, i)] (Gen.lunit j) []) *
        gen k (α m) lam [(-1, j)] (Gen.cross i j) [(-1, j)] *
        ((glBubble k m (wordAct (act (α m)) [(1, i), (-1, j)] lam) j : k) •
          gen k (α m) lam [] (Gen.lcounit j) [(1, i), (-1, j)])
    sigma k (α m) lam i j * s' - (glScalar k m j i : k) • 1 ∈
        U.rel (α m) (h m) k (glQ k m) (glBubble k m) lam [(1, i), (-1, j)] [(1, i), (-1, j)] ∧
      s' * sigma k (α m) lam i j - (glScalar k m j i : k) • 1 ∈
        U.rel (α m) (h m) k (glQ k m) (glBubble k m) lam [(-1, j), (1, i)] [(-1, j), (1, i)] := by
  have h' := KacMoody.Sanity.U_sigma_mul_rescaled_sigma' k (α m) (h m) (glQ k m) (glBubble k m)
    Fact.out i j hij lam
  simp only [(QuantumGroup.ReductiveDatum.gl m).coroot_root] at h'
  rwa [show (QuantumGroup.ReductiveDatum.gl m).cartan = QuantumGroup.glCartan m from rfl,
    coeff_glQ k (Ne.symm hij)] at h'

/-- With the normalised cups and caps the crossing is cyclic up to the scalars: `t i j` times
the mate by the second duality is `t j i` times the mate by the first. -/
theorem cyclic_normalised (hij : i ≠ j) :
    let X₁ : PreCell k (Letter (Fin (m - 1))) (Gen (Fin (m - 1)) (Fin m → ℤ) _) :=
      gen k (α m) lam [] (Gen.unit j) [(-1, i), (-1, j)] *
        gen k (α m) lam [(-1, j)] (Gen.unit i) [(1, j), (-1, i), (-1, j)] *
        gen k (α m) lam [(-1, j), (-1, i)] (Gen.cross i j) [(-1, i), (-1, j)] *
        gen k (α m) lam [(-1, j), (-1, i), (1, j)] (Gen.counit i) [(-1, j)] *
        gen k (α m) lam [(-1, j), (-1, i)] (Gen.counit j) []
    let Y₁ : PreCell k (Letter (Fin (m - 1))) (Gen (Fin (m - 1)) (Fin m → ℤ) _) :=
      ((((glBubble k m lam i)⁻¹ : kˣ) : k) • gen k (α m) lam [(-1, i), (-1, j)] (Gen.lunit i) []) *
        ((((glBubble k m (lam - α m i) j)⁻¹ : kˣ) : k) •
          gen k (α m) lam [(-1, i), (-1, j), (1, i)] (Gen.lunit j) [(-1, i)]) *
        gen k (α m) lam [(-1, i), (-1, j)] (Gen.cross i j) [(-1, j), (-1, i)] *
        ((glBubble k m (lam - α m j) j : k) •
          gen k (α m) lam [(-1, i)] (Gen.lcounit j) [(1, i), (-1, j), (-1, i)]) *
        ((glBubble k m (lam - α m i - α m j) i : k) •
          gen k (α m) lam [] (Gen.lcounit i) [(-1, j), (-1, i)])
    (glScalar k m i j : k) • Y₁ - (glScalar k m j i : k) • X₁ ∈
      U.rel (α m) (h m) k (glQ k m) (glBubble k m) lam [(-1, i), (-1, j)] [(-1, j), (-1, i)] := by
  have h' := KacMoody.Sanity.U_rescaled_cross_cyclic k (α m) (h m) (glQ k m) (glBubble k m)
    Fact.out i j hij lam
  simp only [(QuantumGroup.ReductiveDatum.gl m).coroot_root] at h'
  rwa [show (QuantumGroup.ReductiveDatum.gl m).cartan = QuantumGroup.glCartan m from rfl,
    coeff_glQ k hij, coeff_glQ k (Ne.symm hij)] at h'

/-- Strands of the colours `i` and `i + 1` that cross twice are minus the dot on `i` plus the
dot on `i + 1`: the value of `Q i (i + 1)`. -/
theorem double_crossing_next (hj : (j : ℕ) = i + 1) :
    gen k (α m) lam [] (Gen.cross i j) [] * gen k (α m) lam [] (Gen.cross j i) [] -
        (-gen k (α m) lam [] (Gen.dot i) [(1, j)] + gen k (α m) lam [(1, i)] (Gen.dot j) []) ∈
      U.rel (α m) (h m) k (glQ k m) (glBubble k m) lam [(1, i), (1, j)] [(1, i), (1, j)] := by
  have hij : j ≠ i := fun e => by simp [e] at hj
  have h' := KacMoody.Sanity.coreRel_mem_ideal (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) (k := k) (α := α m) (Q := glQ k m)
    (R := fun a x y =>
      coreRel k (α m) (glQ k m) a x y ∪ extendedRel k (α m) (h m) (glBubble k m) a x y)
    (fun _ _ _ => Set.subset_union_left) (lam := lam) (x := [(1, i), (1, j)])
    (y := [(1, i), (1, j)])
    (ρ := gen k (α m) lam [] (Gen.cross i j) [] * gen k (α m) lam [] (Gen.cross j i) [] -
      KLRAlgebra.evalTwo (glQ k m j i) 1 (gen k (α m) lam [(1, i)] (Gen.dot j) [])
        (gen k (α m) lam [] (Gen.dot i) [(1, j)]))
    (Or.inl ⟨i, j, rfl, rfl, rfl⟩)
  have hne : ¬(i : ℕ) = (i : ℕ) + 1 + 1 := by omega
  convert h' using 2
  rw [show glQ k m j i = MvPolynomial.monomial (Finsupp.single 0 1) 1 +
      MvPolynomial.monomial (Finsupp.single 1 1) (-1 : k) by
    simp [glQ, glScalar, hij, hj, hne, MvPolynomial.X],
    KLRAlgebra.evalTwo_add, KLRAlgebra.evalTwo_monomial, KLRAlgebra.evalTwo_monomial]
  simp [add_comm]

end Relations

section Choice

/-- The bubble parameters compatible with `glQ` are exactly those that change along every simple
root `α j` by the scalar `t i j`. -/
theorem isBubbleCompatible_glQ_iff (c : (Fin m → ℤ) → Fin (m - 1) → kˣ) :
    IsBubbleCompatible (α m) (h m) (glQ k m) c ↔
      ∀ lam i j, c (lam + α m j) i = glScalar k m i j * c lam i := by
  refine ⟨fun hc lam i j => ?_, fun hc => isBubbleCompatible_of_scalars
    (a := (QuantumGroup.glCartan m).cartan)
    (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j) (t := glScalar k m)
    (fun _ _ hij => coeff_glQ k hij) (fun i => by simp [glScalar]) hc⟩
  rcases eq_or_ne i j with rfl | hij
  · simp [hc.1, glScalar]
  · refine Units.ext ?_
    rw [hc.2 lam i j hij, Units.val_mul, ← coeff_glQ k hij]
    simp only [(QuantumGroup.ReductiveDatum.gl m).coroot_root]
    rfl

/-- The signs cannot be left out: for `gl_3` over the integers the parameters `1` are not
compatible with `glQ`. -/
theorem not_isBubbleCompatible_one :
    ¬ IsBubbleCompatible (α 3) (h 3) (glQ ℤ 3) fun _ _ => 1 := fun hc => by
  have h' := (isBubbleCompatible_glQ_iff ℤ fun _ _ => 1).1 hc 0 0 1
  simp [glScalar] at h'

/-- The choice of the signs is immaterial: for every parameters `c` compatible with `glQ` the
functors that fix dots and crossings and multiply the cups `η'` by `glBubble / c` keep the
1-morphisms and are bijective on 2-morphisms. -/
theorem glBubble_harmless (c : (Fin m → ℤ) → Fin (m - 1) → kˣ)
    [Fact (IsBubbleCompatible (α m) (h m) (glQ k m) c)] (lam mu : Fin m → ℤ) :
    let F : ∀ a b : Fin m → ℤ,
        (U.obj k (α m) (h m) (glQ k m) (glBubble k m) a ⟶
          U.obj k (α m) (h m) (glQ k m) (glBubble k m) b) ⥤
        (U.obj k (α m) (h m) (glQ k m) c a ⟶ U.obj k (α m) (h m) (glQ k m) c b) :=
      (rescaling_bubbleScale
        (Fact.out : IsBubbleCompatible (α m) (h m) (glQ k m) (glBubble k m))
        (Fact.out : IsBubbleCompatible (α m) (h m) (glQ k m) c)).homFunctor
    (∀ f, ((F lam mu).obj f).1 = f.1) ∧
      (∀ f g : U.obj k (α m) (h m) (glQ k m) (glBubble k m) lam ⟶
          U.obj k (α m) (h m) (glQ k m) (glBubble k m) mu,
        Function.Bijective ((F lam mu).map : (f ⟶ g) → _)) ∧
      (∀ i, (F lam (lam + α m i)).map (U.dot k (α m) (h m) (glQ k m) (glBubble k m) i lam) =
        U.dot k (α m) (h m) (glQ k m) c i lam) ∧
      ∀ i, (F lam lam).map (U.lunit k (α m) (h m) (glQ k m) (glBubble k m) i lam) =
        ((glBubble k m lam i * (c lam i)⁻¹ : kˣ) : k) •
          U.lunit k (α m) (h m) (glQ k m) c i lam :=
  KacMoody.Sanity.U_bubbleParameter_harmless k (α m) (h m) (glQ k m) (glBubble k m) c lam mu

end Choice

section Model

variable [Nontrivial k]

/-- The identity of `E 1_{(0,1)}` in the 2-category of `gl_2` is not zero. -/
theorem id_E_ne_zero :
    let e := U.E k (α 2) (h 2) (glQ k 2) (glBubble k 2) 0 ![0, 1] (![0, 1] + α 2 0) rfl
    𝟙 e ≠ 0 :=
  GlTwoModel.id_E_ne_zero

/-- The dot on `E 1_{(0,1)}` in the 2-category of `gl_2` is no multiple of the identity. -/
theorem dot_ne_smul_id (r : k) :
    let e := U.E k (α 2) (h 2) (glQ k 2) (glBubble k 2) 0 ![0, 1] (![0, 1] + α 2 0) rfl
    U.dot k (α 2) (h 2) (glQ k 2) (glBubble k 2) 0 ![0, 1] ≠ r • 𝟙 e :=
  GlTwoModel.dot_ne_smul_id r

/-- Shifts matter: there is a non-zero 2-morphism from `E 1_{(0,1)}{2}` to `E 1_{(0,1)}{0}`, the
dot. -/
theorem nontrivial_hom_shift :
    let e := U.E k (α 2) (h 2) (glQ k 2) (glBubble k 2) 0 ![0, 1] (![0, 1] + α 2 0) rfl
    let a : CategorifiedGl k 2 :=
      FormalSums.of ⟨U.obj k (α 2) (h 2) (glQ k 2) (glBubble k 2) ![0, 1]⟩
    let b : CategorifiedGl k 2 :=
      FormalSums.of ⟨U.obj k (α 2) (h 2) (glQ k 2) (glBubble k 2) (![0, 1] + α 2 0)⟩
    let F : a ⟶ b := ⟨PUnit, fun _ => Shifted.Hom.mk e 2⟩
    let G : a ⟶ b := ⟨PUnit, fun _ => Shifted.Hom.mk e 0⟩
    Nontrivial (F ⟶ G) := by
  intro e a b F G
  refine ⟨fun _ _ => ⟨U.dot k (α 2) (h 2) (glQ k 2) (glBubble k 2) 0 ![0, 1],
      Grading.mem_of_eq (show (2 : ℤ) = 2 - 0 by norm_num)
        (dot_cross_mem_deg k (0 : Fin (2 - 1)) 0 ![0, 1]).1⟩,
    fun _ _ => ⟨0, zero_mem _⟩, fun hd => ?_⟩
  refine GlTwoModel.dot_ne_smul_id (0 : k) ?_
  rw [zero_smul]
  exact congrArg Subtype.val (congrFun (congrFun hd ⟨⟩) ⟨⟩)

/-- The dot on `E 1_{(0,1)}` of `gl_2` has no degree but `2`: the grading is not trivial. -/
theorem dot_deg_unique {n : ℤ} (hn : n ≠ 2) :
    let e := U.E k (α 2) (h 2) (glQ k 2) (glBubble k 2) 0 ![0, 1] (![0, 1] + α 2 0) rfl
    U.dot k (α 2) (h 2) (glQ k 2) (glBubble k 2) 0 ![0, 1] ∉
      (CategorifiedGl.grading k).deg e e n :=
  GlTwoModel.dot_notMem_deg hn

end Model

end FoamCat.CategorifiedGlSanity
