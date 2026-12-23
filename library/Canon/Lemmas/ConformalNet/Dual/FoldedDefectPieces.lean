/-
Pieces of a folded interval.
-/
import Canon.Lemmas.ConformalNet.Dual.FoldedDefectTensor
import Canon.Lemmas.VonNeumann.ScalarBimodule

/-!
# Pieces of a folded interval

In an interval folded at the colour change a piece `s` of one colour appears twice, as `s` and as
`-s`. A family of elements is folded on `s` when it generates the algebras of these two copies and
nothing more; such families commute when the pieces have disjoint interiors, and together with a
middle piece they generate everything.

## Main definitions

* `ConformalNet.Net.IsFolded`: a family of elements generates two copies of a piece.

## Main results

* `ConformalNet.Net.IsFolded.commute`, `IsFolded.commute_folded`: locality.
* `ConformalNet.Net.IsFolded.le_of_middle`: generation by a piece and a middle piece.
* `ConformalNet.Net.extendsToDouble_trivial`: the vacuum sector axiom for scalar maps.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Interval.Emb

variable {I J : Interval}

/-- The image of an increasing embedding. -/
theorem range_eq_Icc_of_isPreserving (f : Emb I J) (hf : f.IsPreserving) :
    f.range = Icc (f ⟨I.lo, I.lo_mem⟩ : ℝ) (f ⟨I.hi, I.hi_mem⟩ : ℝ) := by
  have : PreconnectedSpace I.carrier := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  refine Subset.antisymm ?_ fun y hy => intermediate_value_univ _ _ f.continuous hy
  rintro _ ⟨x, rfl⟩
  exact ⟨Subtype.coe_le_coe.2 (hf.monotone x.2.1), Subtype.coe_le_coe.2 (hf.monotone x.2.2)⟩

end Interval.Emb

namespace BiInterval

variable {I : BiInterval} {K : Interval}

/-- The image of an embedding read in the oriented segment. -/
theorem range_toOriented_comp_ite (g : Interval.Emb K I.toInterval) :
    (I.toOriented.comp g).range = if I.positive then g.range else -g.range := by
  have h : ∀ u, ((I.toOriented.comp g) u : ℝ) = I.sign * g u := fun _ => rfl
  cases hp : I.positive <;> ext y <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Interval.Emb.range, Set.mem_neg, Set.mem_range, h,
      sign, hp, one_mul, neg_one_mul, neg_eq_iff_eq_neg]

end BiInterval

namespace Net

variable {A : Net} {O : Interval} {ι : Type*}

/-- The family `φ` generates the copies `s` and `-s` of a piece of `O` and lies in their
algebras. -/
def IsFolded (A : Net) (O : Interval) (s : Set ℝ) (φ : ι → (A.alg O).Elements) : Prop :=
  ∃ (J₁ J₂ : Interval) (j₁ : Interval.Emb J₁ O) (j₂ : Interval.Emb J₂ O),
    j₁.range = s ∧ j₂.range = -s ∧ (∀ x, ∃ z, φ z = A.map j₁ x) ∧
      (∀ x, ∃ z, φ z = A.map j₂ x) ∧
      ∀ R : VonNeumannAlgebra (A.alg O).space, (∀ x, (A.map j₁ x).1 ∈ R) →
        (∀ x, (A.map j₂ x).1 ∈ R) → ∀ z, (φ z).1 ∈ R

/-- An element commutes with all of a family as soon as it and its adjoint do so with the images
of two maps generating it. -/
theorem IsFolded.commute_of_pieces {s : Set ℝ} {φ : ι → (A.alg O).Elements}
    (h : A.IsFolded O s φ) {c : (A.alg O).Elements}
    (hc : ∀ {J : Interval} (j : Interval.Emb J O), (j.range = s ∨ j.range = -s) → ∀ x,
      Commute c (A.map j x) ∧ Commute (star c) (A.map j x)) (z : ι) : Commute c (φ z) := by
  obtain ⟨J₁, J₂, j₁, j₂, h₁, h₂, -, -, hR⟩ := h
  have hS : ∀ t ∈ ({c.1, star c.1} : Set ((A.alg O).space →L[ℂ] (A.alg O).space)),
      star t ∈ ({c.1, star c.1} : Set ((A.alg O).space →L[ℂ] (A.alg O).space)) := by
    rintro _ (rfl | rfl)
    · exact .inr rfl
    · exact .inl (star_star _)
  have hin : ∀ {J : Interval} (j : Interval.Emb J O), (j.range = s ∨ j.range = -s) → ∀ x,
      (A.map j x).1 ∈ ofCommutant {c.1, star c.1} := fun j hj x =>
    (mem_ofCommutant_of_star_mem hS).2 (by
      rintro _ (rfl | rfl)
      · exact congrArg Subtype.val (hc j hj x).1.eq
      · exact congrArg Subtype.val (hc j hj x).2.eq)
  exact Subtype.ext <| (mem_ofCommutant_of_star_mem hS).1
    (hR _ (hin j₁ (.inl h₁)) (hin j₂ (.inr h₂)) z) _ (.inl rfl)

/-- **Locality against an interval.** -/
theorem IsFolded.commute (hA : A.IsConformal) {s : Set ℝ} {φ : ι → (A.alg O).Elements}
    (h : A.IsFolded O s φ) {L : Interval} (k : Interval.Emb L O)
    (h₁ : Disjoint (interior k.range) (interior s))
    (h₂ : Disjoint (interior k.range) (interior (-s))) (x : (A.alg L).Elements) (z : ι) :
    Commute (A.map k x) (φ z) := by
  refine h.commute_of_pieces (fun j hj y => ?_) z
  rw [← A.map_star]
  rcases hj with hj | hj
  · exact ⟨hA.locality k j (by rwa [hj]) x y, hA.locality k j (by rwa [hj]) _ y⟩
  · exact ⟨hA.locality k j (by rwa [hj]) x y, hA.locality k j (by rwa [hj]) _ y⟩

/-- **Locality of two folded pieces on the same side of the colour change.** -/
theorem IsFolded.commute_folded (hA : A.IsConformal) {κ : Type*} {s t : Set ℝ}
    {φ : ι → (A.alg O).Elements} {ψ : κ → (A.alg O).Elements} (hφ : A.IsFolded O s φ)
    (hψ : A.IsFolded O t ψ) (h : Disjoint (interior s) (interior t))
    (h' : Disjoint (interior s) (interior (-t))) (z : ι) (w : κ) : Commute (φ z) (ψ w) := by
  have hn : ∀ u v : Set ℝ, Disjoint (interior u) (interior v) →
      Disjoint (interior (-u)) (interior (-v)) := fun u v huv => by
    have e := (Homeomorph.neg ℝ).preimage_interior
    simp only [Homeomorph.coe_neg, Set.neg_preimage] at e
    rw [← e, ← e]
    exact huv.preimage _
  refine (hφ.commute_of_pieces (c := ψ w) (fun j hj x => ?_) z).symm
  have key : ∀ y, Commute (A.map j y) (ψ w) := fun y => by
    refine hψ.commute hA j ?_ ?_ y w <;> rcases hj with hj | hj <;> rw [hj]
    · exact h
    · simpa using hn _ _ h'
    · exact h'
    · exact hn _ _ h
  refine ⟨(key x).symm, ?_⟩
  have h2 := (key (star x)).star_star
  rw [← A.map_star, star_star] at h2
  exact h2.symm

/-- An algebra with the images of two pieces covering an interval holds the algebra of the
interval. -/
theorem IsConformal.map_mem_of_cover (hA : A.IsConformal) {L J₁ J₂ : Interval}
    (k : Interval.Emb L O) (hk : ∀ t, (k t : ℝ) = t) (f : Interval.Emb J₁ O)
    (g : Interval.Emb J₂ O) (h : f.range ∪ g.range = L.carrier)
    (R : VonNeumannAlgebra (A.alg O).space) (hf : ∀ x, (A.map f x).1 ∈ R)
    (hg : ∀ y, (A.map g y).1 ∈ R) (z : (A.alg L).Elements) : (A.map k z).1 ∈ R := by
  have hfL : f.range ⊆ L.carrier := h ▸ subset_union_left
  have hgL : g.range ⊆ L.carrier := h ▸ subset_union_right
  have hkp : k.IsPreserving := fun a b hab => by
    show (k a : ℝ) < k b
    rw [hk, hk]
    exact hab
  exact IsNormalMap.apply_mem_of_generators
    (hA.le_generated (f.corestrict L hfL) (g.corestrict L hgL) (by
      rw [Interval.Emb.range_corestrict, Interval.Emb.range_corestrict]; exact h))
    (A.normalMapHom k hkp).rep (A.map_normal k) R (by
      rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
      · refine ⟨A.map (f.corestrict L hfL) x, rfl, ?_⟩
        show (A.map k (A.map _ x)).1 ∈ R
        rw [A.map_map_eq k _ f (fun t => hk _)]
        exact hf x
      · refine ⟨A.map (g.corestrict L hgL) y, rfl, ?_⟩
        show (A.map k (A.map _ y)).1 ∈ R
        rw [A.map_map_eq k _ g (fun t => hk _)]
        exact hg y) z

/-- An algebra with the image of an embedding onto the whole interval is everything. -/
theorem IsConformal.le_of_range_eq (hA : A.IsConformal) {L : Interval} (k : Interval.Emb L O)
    (hk : k.range = O.carrier) {R : VonNeumannAlgebra (A.alg O).space}
    (hR : ∀ x, (A.map k x).1 ∈ R) : (A.alg O).alg ≤ R :=
  (hA.le_generated k k (by rw [hk, Set.union_self])).trans (generated_le (by
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> exact hR x))

/-- **Generation by a folded end piece and a middle piece.** -/
theorem IsFolded.le_of_middle (hA : A.IsConformal) {s : Set ℝ} {φ : ι → (A.alg O).Elements}
    (h : A.IsFolded O s φ) {L : Interval} (k : Interval.Emb L O) {c d p q : ℝ} (hcd : c < d)
    (hk : k.range = Icc c d) (hp : O.lo < p) (hq : q < O.hi) (hcp : c ≤ p) (hqd : q ≤ d)
    (hs : (s = Icc O.lo p ∧ -s = Icc q O.hi) ∨ (s = Icc q O.hi ∧ -s = Icc O.lo p))
    {R : VonNeumannAlgebra (A.alg O).space} (hkR : ∀ x, (A.map k x).1 ∈ R)
    (hφR : ∀ z, (φ z).1 ∈ R) : (A.alg O).alg ≤ R := by
  obtain ⟨J₁, J₂, j₁, j₂, h₁, h₂, e₁, e₂, -⟩ := h
  have hj₁ : ∀ x, (A.map j₁ x).1 ∈ R := fun x => by
    obtain ⟨z, hz⟩ := e₁ x
    exact hz ▸ hφR z
  have hj₂ : ∀ x, (A.map j₂ x).1 ∈ R := fun x => by
    obtain ⟨z, hz⟩ := e₂ x
    exact hz ▸ hφR z
  have key : ∀ {Jl Jh : Interval} (l : Interval.Emb Jl O) (u : Interval.Emb Jh O),
      l.range = Icc O.lo p → u.range = Icc q O.hi → (∀ x, (A.map l x).1 ∈ R) →
      (∀ x, (A.map u x).1 ∈ R) → (A.alg O).alg ≤ R := fun {Jl Jh} l u hl hu hlR huR => by
    obtain ⟨c', d', hc', -, hd', hk'⟩ := k.range_eq_Icc
    obtain ⟨rfl, rfl⟩ := (Icc_eq_Icc_iff hcd.le).1 (hk ▸ hk')
    let M : Interval := ⟨O.lo, max p d, hp.trans_le (le_max_left _ _)⟩
    have hpO : p ≤ O.hi := by
      have hpm : p ∈ l.range := hl ▸ right_mem_Icc.2 hp.le
      obtain ⟨t, ht⟩ := hpm
      exact le_of_eq_of_le ht.symm (l t).2.2
    have hmax : max p d ≤ O.hi := max_le hpO hd'
    let m : Interval.Emb M O := Interval.Emb.incl (le_refl O.lo) hmax
    have hm := hA.map_mem_of_cover m (fun _ => rfl) l k (by
      rw [hl, hk, Icc_union_Icc' hcp (hc'.trans hcd.le), min_eq_left hc']
      rfl) R hlR hkR
    refine (hA.le_generated m u ?_).trans (generated_le ?_)
    · rw [hu, Interval.Emb.range_incl]
      show Icc O.lo (max p d) ∪ Icc q O.hi = Icc O.lo O.hi
      have hqO : O.lo ≤ q := by
        have hqm : q ∈ u.range := hu ▸ left_mem_Icc.2 hq.le
        obtain ⟨t, ht⟩ := hqm
        exact le_of_le_of_eq (u t).2.1 ht
      rw [Icc_union_Icc' (hqd.trans (le_max_right p d)) O.lt.le, min_eq_left hqO,
        max_eq_right hmax]
    · rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
      exacts [hm x, huR y]
  rcases hs with ⟨e, e'⟩ | ⟨e, e'⟩
  · exact key j₁ j₂ (h₁.trans e) (h₂.trans e') hj₁ hj₂
  · exact key j₂ j₁ (h₂.trans e') (h₁.trans e) hj₂ hj₁

/-- An element of the trivial algebra is a scalar. -/
theorem exists_eq_smul_one (x : scalarAlgebra.Elements) : ∃ c : ℂ, x = c • 1 :=
  ⟨_, ScalarBimodule.eq_smul_one x⟩

/-- A unital linear map of the trivial algebra takes scalar values. -/
theorem exists_map_eq_smul_one {M : VonNeumannAlgCat.{0}}
    (φ : scalarAlgebra.Elements →ₗ[ℂ] M.Elements) (h : φ 1 = 1) (x : scalarAlgebra.Elements) :
    ∃ c : ℂ, φ x = c • 1 :=
  (exists_eq_smul_one x).imp fun c hc => by rw [hc, map_smul, h]

/-- For the trivial net every pair of embeddings extends. -/
theorem extendsToDouble_trivial {J D : Interval} {M : VonNeumannAlgCat.{0}}
    (φ : (Net.trivial.alg J).Elements →ₗ[ℂ] M.Elements) (h : φ 1 = 1) (S : StandardForm M.alg)
    (σ τ : Interval.Emb J D) : Net.trivial.ExtendsToDouble M φ σ τ := by
  have hscal : ∀ c : ℂ, ScalarBimodule.act S.space
      (c • (1 : ScalarBimodule.scalar.toStarSubalgebra)) = c • 1 := fun c => by
    rw [map_smul, _root_.map_one]
  refine ⟨S, ScalarBimodule.act S.space, ScalarBimodule.isNormalMap_act _, fun x => ?_,
    fun x => ?_⟩
  all_goals
    obtain ⟨c, hc⟩ := exists_eq_smul_one x
    have hφ : φ x = c • 1 := (congrArg φ hc).trans ((map_smul φ c 1).trans (congrArg (c • ·) h))
    refine ((congrArg (ScalarBimodule.act S.space) hc).trans (hscal c)).trans ?_
    rw [hφ]
  · rw [map_smul, _root_.map_one]
  · rw [map_smul, _root_.map_one, MulOpposite.unop_smul, MulOpposite.unop_one]

end Net

/-- Two families generate the source of an isomorphism when their images generate its target. -/
theorem isGeneratedBy_of_bijective {M N : VonNeumannAlgCat.{0}} {ι κ : Type*}
    (e : NormalStarAlgHom M.alg N.alg) (he : Function.Bijective e.toStarAlgHom)
    (a : ι → M.Elements) (b : κ → M.Elements)
    (h : ∀ R : VonNeumannAlgebra N.space, (∀ x, (e (a x)).1 ∈ R) → (∀ y, (e (b y)).1 ∈ R) →
      N.alg ≤ R) :
    M.alg.IsGeneratedBy (Set.range (fun x => (a x).1) ∪ Set.range fun y => (b y).1) := by
  refine ⟨by rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩); exacts [(a x).2, (b y).2], fun R hR x hx => ?_⟩
  obtain ⟨σ, hσ, -⟩ := e.exists_inverse he
  have hi : ∀ w, σ (e w) = w := fun w => congrArg (fun f => f w) hσ
  have hgen := h (generated (Set.range (fun x => (e (a x)).1) ∪ Set.range fun y => (e (b y)).1))
    (fun x => subset_generated _ (.inl ⟨x, rfl⟩)) fun y => subset_generated _ (.inr ⟨y, rfl⟩)
  have h' := IsNormalMap.apply_mem_of_generators hgen σ.rep σ.isNormal R (by
    rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
    · refine ⟨e (a y), rfl, ?_⟩
      show (σ (e (a y))).1 ∈ R
      rw [hi]
      exact hR (.inl ⟨y, rfl⟩)
    · refine ⟨e (b y), rfl, ?_⟩
      show (σ (e (b y))).1 ∈ R
      rw [hi]
      exact hR (.inr ⟨y, rfl⟩)) (e ⟨x, hx⟩)
  rwa [show σ.rep (e ⟨x, hx⟩) = x from congrArg Subtype.val (hi ⟨x, hx⟩)] at h'

end ConformalNet
