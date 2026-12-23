import Canon.Lemmas.FiniteGauge.Classification
import Mathlib.CategoryTheory.Conj
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp

/-!
# Counting principal bundles through framed bundles

A framing of a principal bundle over a family of points of the base is a point of the fibre over
each of them.  When every point of the base can be joined to one of the chosen points, a bundle
map is determined by its values on a framing, and a bundle with `#Aut P` automorphisms has
`#Γ ^ n / #Aut P` framings up to isomorphism.  Hence a sum over isomorphism classes of bundles
of a quantity divided by `#Aut P` is a sum over any finite set that classifies framed bundles,
divided by `#Γ ^ n`.

* `CategoryTheory.finsum_isoClass_eq_finsum_div`: the counting argument, for the objects of
  any category that carry framings.
* `IsQuotientCoveringMap.eq_of_equivariant_of_joined`: two equivariant maps over the base that
  agree at a point agree over the path component of its image.
* `FiniteGauge.PrincipalBundleB.card_framing`: a bundle has `#Γ ^ n` framings over `n` points.
* `FiniteGauge.finsum_isoClass_eq_finsum_framed_div`: the sum over isomorphism classes of
  bundles, computed on a set that classifies framed bundles.
* `FiniteGauge.PrincipalBundleB.finite_aut_of_joined`, `FiniteGauge.finite_isoClass_of_framed`:
  finitely many automorphisms, finitely many isomorphism classes.
-/

open Function

namespace CategoryTheory

/-- Counting the objects of a category through their framings.  Let every object `P` of the
category `B` carry a set `Fr P` of framings, of the same finite cardinality `N ≠ 0` for all
objects, and let isomorphisms carry framings to framings.  Let `col` send a framed object to a
point of the finite set `C`, unchanged under isomorphisms, such that every point of `C` is
attained and two framed objects with the same image are isomorphic by exactly one isomorphism
matching the framings.  If the function `F` on `C` and the function `Z` on isomorphism classes
satisfy `Z ⟦P⟧ = F (col P s) / #Aut P` for every framed object `(P, s)`, then the sum of `Z`
over the isomorphism classes is the sum of `F` over `C` divided by `N`. -/
theorem finsum_isoClass_eq_finsum_div {B : Type*} [Category B] {C : Type*} [Finite C]
    {Fr : B → Type*} (K : Type*) [Field K] [CharZero K] (N : ℕ) (hN : N ≠ 0)
    (hcard : ∀ P : B, Nat.card (Fr P) = N)
    (push : ∀ {P Q : B}, (P ≅ Q) → Fr P → Fr Q) (col : ∀ P, Fr P → C)
    (col_push : ∀ {P Q : B} (f : P ≅ Q) (s : Fr P), col Q (push f s) = col P s)
    (hex : ∀ c : C, ∃ P, ∃ s : Fr P, col P s = c)
    (huniq : ∀ (P Q : B) (s : Fr P) (t : Fr Q), col P s = col Q t →
      ∃! f : P ≅ Q, push f s = t)
    (Z : Quotient (isIsomorphicSetoid B) → K) (F : C → K)
    (hZ : ∀ (P : B) (s : Fr P),
      Z (Quotient.mk (isIsomorphicSetoid B) P) = F (col P s) / (Nat.card (Aut P) : K)) :
    ∑ᶠ q, Z q = (∑ᶠ c, F c) / (N : K) := by
  classical
  replace hZ : ∀ (P : B) (s : Fr P), Z (Quotient.mk (isIsomorphicSetoid B) P) =
      F (col P s) / (Nat.card (P ≅ P) : K) := hZ
  have hne : ∀ P : B, Nonempty (Fr P) := fun P =>
    (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero ((hcard P).trans_ne hN))).1
  choose obj fr hcol using hex
  let f : C → Quotient (isIsomorphicSetoid B) := fun c => Quotient.mk _ (obj c)
  have hf : Surjective f := by
    intro q
    induction q using Quotient.inductionOn with
    | h P =>
      obtain ⟨s⟩ := hne P
      obtain ⟨g, -, -⟩ := huniq (obj (col P s)) P (fr (col P s)) s (hcol (col P s))
      exact ⟨col P s, Quotient.sound ⟨g⟩⟩
  have := Finite.of_surjective f hf
  have := Fintype.ofFinite C
  have := Fintype.ofFinite (Quotient (isIsomorphicSetoid B))
  -- an automorphism is determined by what it does to one framing
  have hinj : ∀ (P : B) (s : Fr P), Injective fun φ : P ≅ P => push φ s := fun P s φ φ' h =>
    (huniq P P s (push φ' s) (col_push φ' s).symm).unique h rfl
  have hautfin : ∀ P : B, Finite (P ≅ P) := fun P => by
    obtain ⟨s⟩ := hne P
    have : Finite (Fr P) := Nat.finite_of_card_ne_zero ((hcard P).trans_ne hN)
    exact Finite.of_injective _ (hinj P s)
  have hautpos : ∀ P : B, (Nat.card (P ≅ P) : K) ≠ 0 := fun P => by
    have := hautfin P
    have : Nonempty (P ≅ P) := ⟨Iso.refl P⟩
    exact_mod_cast (Nat.card_pos (α := P ≅ P)).ne'
  -- the points of `C` over the class of `P`, counted
  have hfibre : ∀ P : B,
      Nat.card {c : C // f c = Quotient.mk _ P} * Nat.card (P ≅ P) = N := by
    intro P
    rw [← hcard P, ← Nat.card_prod]
    have hmem : ∀ c : {c : C // f c = Quotient.mk _ P}, ∃ t : Fr P, col P t = c := by
      rintro ⟨c, hc⟩
      obtain ⟨g⟩ := Quotient.exact hc
      exact ⟨push g (fr c), by rw [col_push, hcol]⟩
    choose t₀ ht₀ using hmem
    refine Nat.card_eq_of_bijective (fun x => push x.2 (t₀ x.1)) ⟨?_, ?_⟩
    · rintro ⟨c, φ⟩ ⟨c', φ'⟩ h
      have hc : c = c' := by
        have h' : col P (push φ (t₀ c)) = col P (push φ' (t₀ c')) := congrArg (col P) h
        rw [col_push, col_push, ht₀, ht₀] at h'
        exact Subtype.ext h'
      subst hc
      exact congrArg (Prod.mk c) (hinj P (t₀ c) h)
    · intro t
      obtain ⟨g⟩ : IsIsomorphic (obj (col P t)) P := by
        obtain ⟨g, -, -⟩ := huniq (obj (col P t)) P (fr (col P t)) t (hcol (col P t))
        exact ⟨g⟩
      let c : {c : C // f c = Quotient.mk _ P} := ⟨col P t, Quotient.sound ⟨g⟩⟩
      obtain ⟨φ, hφ, -⟩ := huniq P P (t₀ c) t (ht₀ c)
      exact ⟨(c, φ), hφ⟩
  -- the value of `F` at a point over the class of `P`
  have hFc : ∀ (P : B) (c : C), f c = Quotient.mk _ P →
      F c = Z (Quotient.mk _ P) * (Nat.card (P ≅ P) : K) := by
    intro P c hc
    obtain ⟨g⟩ := Quotient.exact hc
    have h1 := hZ (obj c) (fr c)
    rw [hcol c, Nat.card_congr (show (obj c ≅ obj c) ≃ (P ≅ P) from g.conjAut.toEquiv)] at h1
    have h2 : Z (Quotient.mk _ (obj c)) = Z (Quotient.mk _ P) := congrArg Z hc
    rw [← h2, h1, div_mul_cancel₀ _ (hautpos P)]
  have hNK : (N : K) ≠ 0 := by exact_mod_cast hN
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, eq_div_iff hNK, Finset.sum_mul,
    ← Finset.sum_fiberwise Finset.univ f F]
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using Quotient.inductionOn with
  | h P =>
    rw [Finset.sum_congr rfl fun c hc => hFc P c (Finset.mem_filter.mp hc).2, Finset.sum_const,
      nsmul_eq_mul, ← hfibre P]
    have hcard' : (Finset.univ.filter fun c => f c = Quotient.mk _ P).card =
        Nat.card {c : C // f c = Quotient.mk _ P} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard']
    push_cast
    exact mul_left_comm _ _ _

end CategoryTheory

namespace IsQuotientCoveringMap

variable {E E' X : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  {p : E → X} {p' : E' → X} {G : Type*} [Group G] [MulAction G E] [MulAction G E']

/-- Two continuous equivariant maps over the base that agree at a point `e` agree at every
point whose image in the base can be joined to the image of `e`. -/
theorem eq_of_equivariant_of_joined (hp : IsQuotientCoveringMap p G)
    (hp' : IsQuotientCoveringMap p' G) {φ ψ : E → E'} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hφp : ∀ a, p' (φ a) = p a) (hψp : ∀ a, p' (ψ a) = p a)
    (hφG : ∀ (g : G) (a : E), φ (g • a) = g • φ a) (hψG : ∀ (g : G) (a : E), ψ (g • a) = g • ψ a)
    {e a : E} (h : φ e = ψ e) (hj : Joined (p e) (p a)) : φ a = ψ a := by
  obtain ⟨γ⟩ := hj
  let m : p ⁻¹' {p a} := hp.isCoveringMap.monodromy (.mk γ) (⟨e, rfl⟩ : p ⁻¹' {p e})
  have hg : hp.fiberEquivGroup m (⟨a, rfl⟩ : p ⁻¹' {p a}) • (m : E) = a :=
    hp.fiberEquivGroup_smul_self m
  rw [← hg, hφG, hψG, hp.isCoveringMap.map_monodromy hp'.isCoveringMap hφ hφp,
    hp.isCoveringMap.map_monodromy hp'.isCoveringMap hψ hψp]
  congr 3
  exact Subtype.ext h

end IsQuotientCoveringMap

universe u v

namespace FiniteGauge

open CategoryTheory MulOpposite

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

namespace PrincipalBundleB

/-- Every fibre of a principal `Γ`-bundle has as many points as `Γ`. -/
theorem card_fiber (P : PrincipalBundleB Γ X) (x : X) :
    Nat.card (P.proj ⁻¹' {x}) = Nat.card Γ := by
  obtain ⟨e⟩ := P.nonempty_fiber x
  rw [Nat.card_congr (P.isQuotientCoveringMap.fiberEquivGroup e),
    Nat.card_congr (opEquiv (α := Γ)).symm]

/-- A principal `Γ`-bundle has `#Γ ^ n` framings over a family of `n` points of the base. -/
theorem card_framing (P : PrincipalBundleB Γ X) {ι : Type*} [Finite ι] (v : ι → X) :
    Nat.card (∀ i, P.proj ⁻¹' {v i}) = Nat.card Γ ^ Nat.card ι := by
  have := Fintype.ofFinite ι
  rw [Nat.card_pi, Finset.prod_congr rfl fun i _ => P.card_fiber (v i), Finset.prod_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card]

/-- If every point of the base can be joined to one of the points `v i`, two morphisms of
principal bundles that agree on a framing over the points `v i` are equal. -/
theorem hom_ext_of_framing {P Q : PrincipalBundleB Γ X} {ι : Type*} (v : ι → X)
    (hv : ∀ x : X, ∃ i, Joined (v i) x) (s : ∀ i, P.proj ⁻¹' {v i}) {f g : P ⟶ Q}
    (h : ∀ i, f.toFun (s i) = g.toFun (s i)) : f = g := by
  refine PrincipalBundleB.Hom.ext (funext fun a => ?_)
  obtain ⟨i, hi⟩ := hv (P.proj a)
  refine P.isQuotientCoveringMap.eq_of_equivariant_of_joined Q.isQuotientCoveringMap
    f.continuous_toFun g.continuous_toFun f.proj_toFun g.proj_toFun f.map_smul' g.map_smul'
    (h i) ?_
  rw [(s i).2]
  exact hi

end PrincipalBundleB

/-- A sum over the isomorphism classes of principal `Γ`-bundles, computed on a finite set that
classifies framed bundles.  Let `v` be a finite family of `n` points of the base such that every
point can be joined to one of them, and call a framing of a bundle a choice of a point of the
fibre over each `v i`.  Let `col` send every framed bundle to a point of the finite set `C`,
such that a bundle map carrying a framing to a framing preserves `col`, every point of `C` is
attained, and two framed bundles with the same image are related by a bundle map matching the
framings.  If `Z ⟦P⟧ = F (col P s) / #Aut P` for every framed bundle `(P, s)`, then the sum of
`Z` over the isomorphism classes of bundles is the sum of `F` over `C` divided by `#Γ ^ n`. -/
theorem finsum_isoClass_eq_finsum_framed_div [Finite Γ] {ι : Type*} [Finite ι] (v : ι → X)
    (hv : ∀ x : X, ∃ i, Joined (v i) x) {C : Type*} [Finite C] (K : Type*) [Field K]
    [CharZero K] (col : ∀ P : PrincipalBundleB Γ X, (∀ i, P.proj ⁻¹' {v i}) → C)
    (col_hom : ∀ {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q) (s : ∀ i, P.proj ⁻¹' {v i})
      (t : ∀ i, Q.proj ⁻¹' {v i}), (∀ i, f.toFun (s i) = t i) → col Q t = col P s)
    (hex : ∀ c : C, ∃ (P : PrincipalBundleB Γ X) (s : ∀ i, P.proj ⁻¹' {v i}), col P s = c)
    (hiso : ∀ (P Q : PrincipalBundleB Γ X) (s : ∀ i, P.proj ⁻¹' {v i})
      (t : ∀ i, Q.proj ⁻¹' {v i}), col P s = col Q t →
        ∃ f : P ⟶ Q, ∀ i, f.toFun (s i) = t i)
    (Z : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)) → K) (F : C → K)
    (hZ : ∀ (P : PrincipalBundleB Γ X) (s : ∀ i, P.proj ⁻¹' {v i}),
      Z (Quotient.mk (isIsomorphicSetoid (PrincipalBundleB Γ X)) P) =
        F (col P s) / (Nat.card (Aut P) : K)) :
    ∑ᶠ q, Z q = (∑ᶠ c, F c) / ((Nat.card Γ : K) ^ Nat.card ι) := by
  have hN : Nat.card Γ ^ Nat.card ι ≠ 0 := pow_ne_zero _ (Nat.card_pos (α := Γ)).ne'
  have key := finsum_isoClass_eq_finsum_div (B := PrincipalBundleB Γ X) (C := C)
    (Fr := fun P => ∀ i, P.proj ⁻¹' {v i}) K (Nat.card Γ ^ Nat.card ι) hN
    (fun P => P.card_framing v)
    (fun {P Q} f s i => ⟨f.hom.toFun (s i), (f.hom.proj_toFun _).trans (s i).2⟩) col
    (fun {P Q} f s => col_hom f.hom s _ fun i => rfl) hex
    (fun P Q s t h => by
      obtain ⟨f, hf⟩ := hiso P Q s t h
      have hiso' : IsIso f := PrincipalBundleB.isIso_hom f
      refine ⟨asIso f, funext fun i => Subtype.ext (hf i), fun g hg => ?_⟩
      refine Iso.ext (PrincipalBundleB.hom_ext_of_framing v hv s fun i => ?_)
      have := congrArg (fun t' : ∀ i, Q.proj ⁻¹' {v i} => (t' i : Q.TotalSpace)) hg
      exact this.trans (hf i).symm)
    Z F hZ
  rw [key]
  push_cast
  rfl

/-- If every point of the base can be joined to one of finitely many points, a principal bundle
with finite group has finitely many automorphisms: an automorphism is determined by the images
of chosen points over these points. -/
theorem PrincipalBundleB.finite_aut_of_joined [Finite Γ] {ι : Type*} [Finite ι] (v : ι → X)
    (hv : ∀ x : X, ∃ i, Joined (v i) x) (P : PrincipalBundleB Γ X) : Finite (Aut P) := by
  have hfin : Finite (∀ i, P.proj ⁻¹' {v i}) :=
    Nat.finite_of_card_ne_zero
      ((P.card_framing v).trans_ne (pow_ne_zero _ (Nat.card_pos (α := Γ)).ne'))
  let s : ∀ i, P.proj ⁻¹' {v i} := fun i => (P.nonempty_fiber (v i)).some
  refine Finite.of_injective (fun (φ : P ≅ P) (i : ι) =>
    (⟨φ.hom.toFun (s i), (φ.hom.proj_toFun _).trans (s i).2⟩ : P.proj ⁻¹' {v i})) ?_
  intro φ ψ h
  refine Iso.ext (PrincipalBundleB.hom_ext_of_framing v hv s fun i => ?_)
  exact congrArg Subtype.val (congrFun h i)

/-- If a finite set classifies the principal bundles with chosen points over a family of points
of the base, there are finitely many isomorphism classes of principal bundles. -/
theorem finite_isoClass_of_framed {ι : Type*} (v : ι → X) {C : Type*} [Finite C]
    (col : ∀ P : PrincipalBundleB Γ X, (∀ i, P.proj ⁻¹' {v i}) → C)
    (hex : ∀ c : C, ∃ (P : PrincipalBundleB Γ X) (s : ∀ i, P.proj ⁻¹' {v i}), col P s = c)
    (hiso : ∀ (P Q : PrincipalBundleB Γ X) (s : ∀ i, P.proj ⁻¹' {v i})
      (t : ∀ i, Q.proj ⁻¹' {v i}), col P s = col Q t →
        ∃ f : P ⟶ Q, ∀ i, f.toFun (s i) = t i) :
    Finite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X))) := by
  choose obj fr hcol using hex
  refine Finite.of_surjective (fun c : C => Quotient.mk _ (obj c)) fun q => ?_
  induction q using Quotient.inductionOn with
  | h P =>
    let s : ∀ i, P.proj ⁻¹' {v i} := fun i => (P.nonempty_fiber (v i)).some
    obtain ⟨f, -⟩ := hiso (obj (col P s)) P (fr (col P s)) s (hcol (col P s))
    have hf : IsIso f := PrincipalBundleB.isIso_hom f
    exact ⟨col P s, Quotient.sound ⟨asIso f⟩⟩

end FiniteGauge
