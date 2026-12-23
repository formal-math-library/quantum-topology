import Canon.CategoryTheory.Enriched.ChainComplexDG
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.Algebra.Homology.Single

/-!
# Tests for the differential graded category of chain complexes

The differential and the composition are computed componentwise in homological indexing, the
cycles of degree `0` are the chain maps, two of them differ by a boundary exactly when they are
chain homotopic, and the two-term complex of a non-identity shows a
non-zero differential.
-/

namespace ChainComplexDGSanity

open CategoryTheory CochainComplex.HomComplex EnrichedDGCategory

universe v u

variable {A : Type u} [Category.{v} A] [Preadditive A] {M N P : ChainComplex A ℤ}

/-- The component `M_{-a} ⟶ N_{-b}` of an element of degree `p`, where `-b = -a + p`. -/
noncomputable def component {p : ℤ} (f : (hom (k := ℤ) M N).X p) (a b : ℤ) (h : -a + p = -b) :
    M.X (-a) ⟶ N.X (-b) :=
  (f : Cochain (reindexUp A M) (reindexUp A N) (-p)).v a b (by omega)

/-- The differential is `d ∘ f - (-1)^p (f ∘ d)`, with the differentials of `M` and `N` lowering
the degree by one. -/
theorem component_d {p : ℤ} (f : (hom (k := ℤ) M N).X p) (a b : ℤ) (h : -a + p = -b) :
    component (((hom (k := ℤ) M N).d p (p - 1)).hom f) a (b + 1) (by omega) =
      component f a b h ≫ N.d (-b) (-(b + 1)) -
        p.negOnePow • (M.d (-a) (-(a + 1)) ≫ component f (a + 1) (b + 1) (by omega)) := by
  have hsign : (-(p - 1)).negOnePow = -p.negOnePow := by
    rw [Int.negOnePow_neg, Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one]
  refine (δ_v (-p) (-(p - 1)) (by omega) (f : Cochain (reindexUp A M) (reindexUp A N) (-p))
    a (b + 1) (by omega) b (a + 1) (by omega) (by omega)).trans ?_
  rw [hsign, Units.neg_smul, ← sub_eq_add_neg]
  rfl

/-- Composition is componentwise composition, without a sign. -/
theorem component_comp {p q n : ℤ} (hn : p + q = n) (g : (hom (k := ℤ) N P).X p)
    (f : (hom (k := ℤ) M N).X q) (a b c : ℤ) (hab : -a + q = -b) (hbc : -b + p = -c) :
    component (EnrichedDGCategory.comp (k := ℤ) p q n hn g f) a c (by omega) =
      component f a b hab ≫ component g b c hbc :=
  Cochain.comp_v (f : Cochain (reindexUp A M) (reindexUp A N) (-q))
    (g : Cochain (reindexUp A N) (reindexUp A P) (-p)) (by omega : -q + -p = -n) a b c (by omega)
    (by omega)

/-- The identity has identities as components. -/
theorem component_id (a : ℤ) :
    component (EnrichedDGCategory.id (k := ℤ) M) a a (add_zero (-a)) = 𝟙 _ :=
  Cochain.ofHom_v (𝟙 (reindexUp A M)) a

/-- The cycles of degree `0` are exactly the chain maps. -/
theorem chainMapCycles_bijective (M N : ChainComplex A ℤ) :
    Function.Bijective fun φ : M ⟶ N => (chainMapCycles A).map φ := by
  constructor
  · intro φ ψ h
    refine (ChainComplex.cochainComplexEquivalence A).functor.map_injective ?_
    exact Cochain.ofHom_injective (congrArg Subtype.val h)
  · intro z
    refine ⟨(ChainComplex.cochainComplexEquivalence A).fullyFaithfulFunctor.preimage
      (Cocycle.homOf (Cocycle.mk z.1 1 (by omega) (LinearMap.mem_ker.1 z.2))), Subtype.ext ?_⟩
    refine (congrArg Cochain.ofHom (Functor.FullyFaithful.map_preimage _ _)).trans ?_
    exact Cocycle.cochain_ofHom_homOf_eq_coe _

/-- Two chain maps differ by the differential of an element of degree `1` exactly when they are
homotopic, homotopies being those of Mathlib between the reindexed maps. -/
theorem exists_d_eq_sub_iff (φ ψ : M ⟶ N) :
    (∃ h : (hom (k := ℤ) M N).X 1, ((hom (k := ℤ) M N).d 1 0).hom h =
        ((chainMapCycles A).map φ).1 - ((chainMapCycles A).map ψ).1) ↔
      Nonempty (Homotopy ((ChainComplex.cochainComplexEquivalence A).functor.map φ)
        ((ChainComplex.cochainComplexEquivalence A).functor.map ψ)) := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨(Cochain.equivHomotopy _ _).symm ⟨z, (eq_add_of_sub_eq hz.symm)⟩⟩
  · rintro ⟨H⟩
    exact ⟨(Cochain.equivHomotopy _ _ H).1,
      eq_sub_of_add_eq (Cochain.equivHomotopy _ _ H).2.symm⟩

/-- The differential is not zero: on the contractible complex `ℤ ⟶ ℤ`, the identity, an element
of degree `1` has the identity as its differential. -/
theorem exists_d_ne_zero :
    ∃ (M : ChainComplex (ModuleCat.{0} ℤ) ℤ) (h : (hom (k := ℤ) M M).X 1),
      ((hom (k := ℤ) M M).d 1 0).hom h ≠ 0 := by
  let X := ModuleCat.of ℤ ℤ
  have hr : (ComplexShape.down ℤ).Rel 1 0 := by simp
  let M : ChainComplex (ModuleCat.{0} ℤ) ℤ := HomologicalComplex.double (𝟙 X) hr
  let g : M.X (-0) ⟶ M.X (-(-1)) := (HomologicalComplex.doubleXIso₁ (𝟙 X) hr one_ne_zero).hom ≫
    (HomologicalComplex.doubleXIso₀ (𝟙 X) hr).inv
  let h : (hom (k := ℤ) M M).X 1 :=
    (Cochain.single (show (reindexUp _ M).X 0 ⟶ (reindexUp _ M).X (-1) from g) (-1) :
      Cochain (reindexUp _ M) (reindexUp _ M) (-1))
  refine ⟨M, h, fun h0 => ?_⟩
  have key := component_d h 0 (-1) (by omega)
  have lhs : component (((hom (k := ℤ) M M).d 1 0).hom h) 0 0 (by omega) = 0 := by
    rw [h0]
    rfl
  have hz : M.d (-0) (-(0 + 1)) = 0 :=
    HomologicalComplex.double_d_eq_zero₀ (𝟙 X) hr _ _ (by omega)
  have hg : component h 0 (-1) (by omega) = g :=
    Cochain.single_v (show (reindexUp _ M).X 0 ⟶ (reindexUp _ M).X (-1) from g) (-1) (by omega)
  rw [hg, hz, Limits.zero_comp, smul_zero, sub_zero] at key
  have hd : g ≫ M.d (-(-1)) (-(-1 + 1)) = 𝟙 (M.X 0) := by
    change g ≫ M.d 1 0 = _
    simp [g, M, HomologicalComplex.double_d _ _ one_ne_zero]
  have h1 : 𝟙 (M.X 0) = 0 := hd.symm.trans (key.symm.trans lhs)
  have h2 : 𝟙 X = 0 := by
    have e := HomologicalComplex.doubleXIso₁ (𝟙 X) hr one_ne_zero
    rw [← e.inv_hom_id, ← Category.id_comp e.hom, h1, Limits.zero_comp, Limits.comp_zero]
  exact one_ne_zero (α := ℤ) (congrArg (fun φ : X ⟶ X => φ.hom (1 : ℤ)) h2)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Two chain maps are homotopic exactly when their reindexed maps of cochain complexes are. -/
theorem nonempty_homotopy_reindexUp_iff (φ ψ : M ⟶ N) :
    Nonempty (Homotopy ((ChainComplex.cochainComplexEquivalence A).functor.map φ)
      ((ChainComplex.cochainComplexEquivalence A).functor.map ψ)) ↔ Nonempty (Homotopy φ ψ) := by
  constructor
  · rintro ⟨h⟩
    refine ⟨{
      hom := fun p q => (M.XIsoOfEq (neg_neg p).symm).hom ≫ h.hom (-p) (-q) ≫
        (N.XIsoOfEq (neg_neg q)).hom
      zero := fun p q hpq => ?_
      comm := fun n => ?_ }⟩
    · rw [h.zero _ _ (by simp only [ComplexShape.up_Rel, ComplexShape.down_Rel] at hpq ⊢; omega),
        Limits.zero_comp, Limits.comp_zero]
    · obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = -m := ⟨-n, (neg_neg n).symm⟩
      have H : ∀ (p q p' q' : ℤ) (hp : p = p') (hq : q = q'), h.hom p q =
          ((reindexUp A M).XIsoOfEq hp).hom ≫ h.hom p' q' ≫
            ((reindexUp A N).XIsoOfEq hq).inv := by
        intro p q p' q' hp hq; subst hp hq; simp
      have e := h.comm m
      rw [dNext_eq _ (i' := m + 1) (by simp), prevD_eq _ (j' := m - 1) (by simp)] at e
      rw [dNext_eq _ (i' := -(m + 1)) (by simp), prevD_eq _ (j' := -(m - 1)) (by simp; omega)]
      refine e.trans ?_
      rw [H (- -(m + 1)) (- -m) (m + 1) m (neg_neg _) (neg_neg _),
        H (- -m) (- -(m - 1)) m (m - 1) (neg_neg _) (neg_neg _)]
      simp [HomologicalComplex.XIsoOfEq]
      rfl
  · rintro ⟨h⟩
    refine ⟨{
      hom := fun p q => h.hom (-p) (-q)
      zero := fun p q hpq => h.zero _ _ (by
        simp only [ComplexShape.up_Rel, ComplexShape.down_Rel] at hpq ⊢
        omega)
      comm := fun n => ?_ }⟩
    have e := h.comm (-n)
    rw [dNext_eq _ (i' := -(n + 1)) (by simp), prevD_eq _ (j' := -(n - 1)) (by simp; omega)] at e
    rw [dNext_eq _ (i' := n + 1) (by simp), prevD_eq _ (j' := n - 1) (by simp)]
    exact e

/-- The zero map and the identity of a non-zero module in degree `0` are distinct cycles. -/
theorem exists_distinct_cycles :
    ∃ (M : ChainComplex (ModuleCat.{0} ℤ) ℤ) (f g : ZeroCycles.mk (k := ℤ) M ⟶ .mk M),
      f ≠ g := by
  refine ⟨(HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj (ModuleCat.of ℤ ℤ),
    (chainMapCycles _).map (𝟙 _), (chainMapCycles _).map 0, fun h => ?_⟩
  have h1 := (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).map_injective
    (((chainMapCycles_bijective _ _).1 h).trans
      ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).map_zero _ _).symm
        |> fun h => ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).map_id
          (ModuleCat.of ℤ ℤ)).trans h)
  have h2 := congrArg (fun φ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => φ.hom (1 : ℤ)) h1
  exact one_ne_zero (α := ℤ) h2

end ChainComplexDGSanity
