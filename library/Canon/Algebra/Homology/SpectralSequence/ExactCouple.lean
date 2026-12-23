import Canon.Algebra.Homology.SpectralSequence.Basic
import Canon.Algebra.Homology.SpectralSequence.ExactCouple.Defs
import Canon.Algebra.Homology.SpectralSequence.ExactCouple.ShortComplex
import Canon.Algebra.Homology.SpectralSequence.ExactCouple.Bigrading
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.LinearAlgebra.Isomorphisms

open CategoryTheory

universe u v

noncomputable section

/-- The complex shape on `Unit` in which `()` is related to itself: a complex of this shape is a
module with an endomorphism `d`, `d ∘ d = 0` (the pages of an ungraded spectral sequence).
Original citation: May, Ponto, More Concise Algebraic Topology, p. 480.
See more: Stacks Project, Tag 011R and Tag 011S; Löh, Group Cohomology & Bounded Cohomology,
Definition 1.10.7.
Catalogue: ht-con-spectral-sequence-of-an-exact-couple. -/
def ComplexShape.unitLoop : ComplexShape Unit where
  Rel _ _ := True
  next_eq _ _ := rfl
  prev_eq _ _ := rfl

namespace ExactCouple

variable {R : Type u} [Ring R] (C : ExactCouple.{u, v} R)

/-- The module `E' = ker d ⧸ im d` (Mathlib's concrete homology of `E →d E →d E`).
Original citation: May, Ponto, More Concise Algebraic Topology, p. 480.
See more: Stacks Project, Tag 011R and Tag 011S; Miller, Lectures on Algebraic Topology, Definition
63.1; Cohen, Bundles, Homotopy, and Manifolds, Definition 2.1.
Catalogue: ht-con-derived-couple. -/
abbrev derivedE : Type v :=
  LinearMap.ker C.shortComplex.g.hom ⧸ LinearMap.range C.shortComplex.moduleCatToCycles

/-- The map `k' : E' → D'` of the derived couple, `k'[z] = k z` (`k z ∈ i(D)` as `jkz = 0`).
Original citation: May, Ponto, More Concise Algebraic Topology, p. 480.
See more: Stacks Project, Tag 011R and Tag 011S; Miller, Lectures on Algebraic Topology, Definition
63.1; Cohen, Bundles, Homotopy, and Manifolds, Definition 2.1.
Catalogue: ht-con-derived-couple. -/
def derivedK : C.derivedE →ₗ[R] LinearMap.range C.i.hom :=
  (LinearMap.range C.shortComplex.moduleCatToCycles).liftQ
    ((C.k.hom ∘ₗ (LinearMap.ker C.shortComplex.g.hom).subtype).codRestrict _
      fun z => (C.exact_ij _).1 z.2)
    (by rintro _ ⟨e, rfl⟩; exact LinearMap.mem_ker.2 (Subtype.ext
      (C.exact_jk.apply_apply_eq_zero (C.k.hom e))))

/-- The class `[j x] ∈ E'` of the cycle `j x` (`d(jx) = jkjx = 0`).
Original citation: May, Ponto, More Concise Algebraic Topology, p. 480.
See more: Stacks Project, Tag 011R and Tag 011S; Miller, Lectures on Algebraic Topology, Definition
63.1; Cohen, Bundles, Homotopy, and Manifolds, Definition 2.1.
Catalogue: ht-con-derived-couple. -/
def cyclesJ : C.D →ₗ[R] C.derivedE :=
  (LinearMap.range C.shortComplex.moduleCatToCycles).mkQ ∘ₗ
    C.j.hom.codRestrict (LinearMap.ker C.shortComplex.g.hom) fun x => LinearMap.mem_ker.2
      ((congrArg C.j.hom (C.exact_jk.apply_apply_eq_zero x)).trans (map_zero _))

/-- The map `j' : D' → E'` of the derived couple, `j'(i x) = [j x]`.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 480.
See more: Stacks Project, Tag 011R and Tag 011S; Miller, Lectures on Algebraic Topology, Definition
63.1; Cohen, Bundles, Homotopy, and Manifolds, Definition 2.1.
Catalogue: ht-con-derived-couple. -/
def derivedJ : LinearMap.range C.i.hom →ₗ[R] C.derivedE :=
  (LinearMap.ker C.i.hom).liftQ C.cyclesJ (fun x hx => by
      obtain ⟨e, rfl⟩ := (C.exact_ki x).1 hx
      exact LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2 ⟨e, rfl⟩)) ∘ₗ
    C.i.hom.quotKerEquivRange.symm.toLinearMap

/-- The derived couple `C' = ⟨i(D), H(E; jk); i', j', k'⟩`; its exactness (May–Ponto, Lemma 24.2.2)
is proved in the fields.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 480.
See more: Stacks Project, Tag 011R and Tag 011S; Löh, Group Cohomology & Bounded Cohomology,
Definition 1.10.7.
Catalogue: ht-con-derived-couple. -/
def derived : ExactCouple.{u, v} R where
  D := ModuleCat.of R (LinearMap.range C.i.hom)
  E := ModuleCat.of R C.derivedE
  i := ModuleCat.ofHom (C.i.hom.restrict fun x _ => LinearMap.mem_range_self _ x)
  j := ModuleCat.ofHom C.derivedJ
  k := ModuleCat.ofHom C.derivedK
  exact_ij := by
    have hJ (x : C.D) : C.derivedJ ⟨C.i.hom x, LinearMap.mem_range_self _ x⟩ = C.cyclesJ x := by
      rw [derivedJ, LinearMap.comp_apply]; erw [LinearMap.quotKerEquivRange_symm_apply_image]; rfl
    rintro ⟨_, x, rfl⟩
    have hc : C.cyclesJ x = 0 ↔ ∃ e, C.j.hom (C.k.hom e) = C.j.hom x := by
      rw [cyclesJ, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        LinearMap.mem_range]
      exact ⟨fun ⟨e, he⟩ => ⟨e, congrArg Subtype.val he⟩, fun ⟨e, he⟩ => ⟨e, Subtype.ext he⟩⟩
    constructor
    · intro h
      obtain ⟨e, he'⟩ := hc.1 ((hJ x).symm.trans h)
      obtain ⟨w, hw⟩ := (C.exact_ij (x - C.k.hom e)).1 (by rw [map_sub, he', sub_self])
      refine Set.mem_range.2 ⟨⟨C.i.hom w, LinearMap.mem_range_self _ w⟩, Subtype.ext ?_⟩
      show C.i.hom (C.i.hom w) = C.i.hom x
      rw [hw, map_sub, C.exact_ki.apply_apply_eq_zero e, sub_zero]
    · rintro ⟨⟨_, w, rfl⟩, hw⟩
      have hw' : C.i.hom (C.i.hom w) = C.i.hom x := congrArg Subtype.val hw
      obtain ⟨e, he⟩ := (C.exact_ki (x - C.i.hom w)).1 (by rw [map_sub, hw', sub_self])
      refine (hJ x).trans (hc.2 ⟨e, ?_⟩)
      rw [he, map_sub, C.exact_ij.apply_apply_eq_zero w, sub_zero]
  exact_jk := by
    have hJ (x : C.D) : C.derivedJ ⟨C.i.hom x, LinearMap.mem_range_self _ x⟩ = C.cyclesJ x := by
      rw [derivedJ, LinearMap.comp_apply]; erw [LinearMap.quotKerEquivRange_symm_apply_image]; rfl
    intro h
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ h
    constructor
    · intro hk
      obtain ⟨x, hx⟩ := (C.exact_jk z.1).1 (congrArg Subtype.val hk)
      refine Set.mem_range.2 ⟨⟨C.i.hom x, LinearMap.mem_range_self _ x⟩, (hJ x).trans ?_⟩
      rw [cyclesJ, LinearMap.comp_apply, Submodule.mkQ_apply]
      exact congrArg Submodule.Quotient.mk (Subtype.ext hx)
    · rintro ⟨⟨_, x, rfl⟩, hx⟩
      have hx' := (hJ x).symm.trans hx
      rw [cyclesJ, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
        LinearMap.mem_range] at hx'
      obtain ⟨e, he⟩ := hx'
      have h' : C.j.hom (C.k.hom e) = C.j.hom x - z.1 := congrArg Subtype.val he
      refine Subtype.ext ?_
      show C.k.hom z.1 = 0
      rw [← sub_sub_cancel (C.j.hom x) z.1, ← h', ← map_sub, C.exact_jk.apply_apply_eq_zero]
  exact_ki := by
    intro y
    simp only [ModuleCat.hom_ofHom]
    rw [Set.mem_range]
    constructor
    · obtain ⟨_, x, rfl⟩ := y
      intro h
      obtain ⟨e, he⟩ := (C.exact_ki (C.i.hom x)).1 (congrArg Subtype.val h)
      have hz : e ∈ LinearMap.ker C.shortComplex.g.hom := LinearMap.mem_ker.2 <|
        show C.j.hom (C.k.hom e) = 0 by rw [he]; exact C.exact_ij.apply_apply_eq_zero x
      exact ⟨Submodule.Quotient.mk ⟨e, hz⟩, Subtype.ext he⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      exact Subtype.ext (C.exact_ki.apply_apply_eq_zero z.1)

/-- The iterated derived couples `C^{(n+1)}`: `C^{(1)} = C`, `C^{(n+2)} = (C^{(n+1)})'`.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 480.
See more: Stacks Project, Tag 011R and Tag 011S; Miller, Lectures on Algebraic Topology, Definition
63.1; Cohen, Bundles, Homotopy, and Manifolds, Definition 2.1.
Catalogue: ht-con-spectral-sequence-of-an-exact-couple. -/
def iterDerived (n : ℕ) : ExactCouple.{u, v} R :=
  Nat.rec (motive := fun _ => ExactCouple.{u, v} R) C (fun _ C' => C'.derived) n

/-- The page of an exact couple: the differential module `(E, d = jk)`.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 480.
See more: Stacks Project, Tag 011R and Tag 011S; Miller, Lectures on Algebraic Topology, Definition
63.1; Cohen, Bundles, Homotopy, and Manifolds, Definition 2.1.
Catalogue: ht-con-spectral-sequence-of-an-exact-couple. -/
def pageComplex : HomologicalComplex (ModuleCat.{v} R) ComplexShape.unitLoop where
  X _ := C.E
  d _ _ := C.differential
  shape _ _ h := absurd trivial h
  d_comp_d' _ _ _ _ _ := C.shortComplex.zero

/-- The spectral sequence of an exact couple: `E^r = E^{(r)}` with `d^r = j^{(r)} k^{(r)}`
(`r ≥ 1`), and `H(E^r, d^r) ≅ E^{r+1}` by construction of the derived couple.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 480.
See more: Stacks Project, Tag 011R and Tag 011S; Miller, Lectures on Algebraic Topology, Definition
63.1; Cohen, Bundles, Homotopy, and Manifolds, Definition 2.1.
Catalogue: ht-con-spectral-sequence-of-an-exact-couple. -/
def spectralSequence : SpectralSequence (ModuleCat.{v} R) (fun _ => ComplexShape.unitLoop) 1 where
  page r _ := (C.iterDerived (r - 1).toNat).pageComplex
  iso r r' _ h _ := ((C.iterDerived (r - 1).toNat).pageComplex.sc ()).moduleCatHomologyIso ≪≫
    eqToIso (congrArg (fun n => (C.iterDerived n).E)
      (by omega : (r - 1).toNat + 1 = (r' - 1).toNat))

variable {C} in
/-- The bigrading induced on the derived couple `C' = ⟨i(D), H(E; jk); i', j', k'⟩` by a bigrading
of `C` in which `i`, `j`, `k` have bidegrees `a`, `b`, `c`: the summand `D'_x` is `D_x ∩ i(D)`,
which is `i(D_{x-a})`, and `E'_x` consists of the classes of the cycles that lie in `E_x`. The maps
`i'`, `j'`, `k'` then have bidegrees `a`, `b - a`, `c`.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.510.
See more: May, A primer on spectral sequences, §2; Miller, Lectures on Algebraic Topology
Convention: the induced bigrading only, for one derived couple and any bidegrees; `D' = i(D)` is graded as a submodule of `D`, the grading for which the usual `deg j^r = (-(r-1), r-1)` holds; the bidegrees of all derived couples of a standard bigrading are `StandardBigrading.iter`. -/
def Bigrading.derived {a b c : ℤ × ℤ} (B : C.Bigrading a b c) :
    C.derived.Bigrading a (b - a) c where
  gradeD x := (B.gradeD x).comap (LinearMap.range C.i.hom).subtype
  gradeE x := ((B.gradeE x).comap (LinearMap.ker C.shortComplex.g.hom).subtype).map
    (LinearMap.range C.shortComplex.moduleCatToCycles).mkQ
  isInternal_D := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨(iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun s v hv hs w hw => ?_, ?_⟩
    · refine (LinearMap.range C.i.hom).injective_subtype
        (((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 B.isInternal_D.submodule_iSupIndep s
          (fun w => (LinearMap.range C.i.hom).subtype (v w)) hv ?_ w hw).trans (map_zero _).symm)
      exact (map_sum (LinearMap.range C.i.hom).subtype v s).symm.trans
        ((congrArg (LinearMap.range C.i.hom).subtype hs).trans (map_zero _))
    · refine eq_top_iff.2 fun d _ => ?_
      obtain ⟨y, rfl⟩ := C.i.hom.surjective_rangeRestrict d
      refine Submodule.iSup_induction B.gradeD (motive := fun y =>
          C.i.hom.rangeRestrict y ∈ ⨆ x, (B.gradeD x).comap (LinearMap.range C.i.hom).subtype)
        (by rw [B.isInternal_D.submodule_iSup_eq_top]; exact Submodule.mem_top)
        (fun w y hy => Submodule.mem_iSup_of_mem (w + a) (B.map_i w (Submodule.mem_map_of_mem hy)))
        (by rw [map_zero]; exact zero_mem _) fun _ _ h₁ h₂ => ?_
      rw [map_add]
      exact add_mem h₁ h₂
  isInternal_E := by
    have hdeg (w : ℤ × ℤ) : (B.gradeE w).map C.differential.hom ≤ B.gradeE (w + (c + b)) := by
      rintro _ ⟨e, he, rfl⟩
      rw [← add_assoc]
      exact B.map_j _ (Submodule.mem_map_of_mem (B.map_k w (Submodule.mem_map_of_mem he)))
    have hE := B.isInternal_E.submodule_iSupIndep
    have key {A G : ℤ × ℤ → Submodule R C.E} (hA : iSup A = ⊤) (hG : iSupIndep G)
        {f : C.E →ₗ[R] C.E} {a : ℤ × ℤ} (hf : ∀ w, (A w).map f ≤ G (w + a)) {x : ℤ × ℤ}
        {y z : C.E} (hz : z ∈ G x) (hyz : f y - z ∈ ⨆ (w) (_ : w ≠ x), G w) :
        ∃ y' ∈ A (x - a), f y' = z := by
      obtain ⟨y', hy', h⟩ : ∃ y' ∈ A (x - a), f y - f y' ∈ ⨆ (w) (_ : w ≠ x), G w := by
        refine Submodule.iSup_induction A
          (motive := fun y => ∃ y' ∈ A (x - a), f y - f y' ∈ ⨆ (w) (_ : w ≠ x), G w)
          (by rw [hA]; exact Submodule.mem_top) (fun w y hy => ?_)
          ⟨0, zero_mem _, by rw [sub_self]; exact zero_mem _⟩ ?_
        · by_cases hw : w = x - a
          · exact ⟨y, hw ▸ hy, by rw [sub_self]; exact zero_mem _⟩
          · refine ⟨0, zero_mem _, ?_⟩
            rw [map_zero, sub_zero]
            exact Submodule.mem_iSup_of_mem (w + a) (Submodule.mem_iSup_of_mem
              (fun h => hw (eq_sub_of_add_eq h)) (hf w (Submodule.mem_map_of_mem hy)))
        · rintro y₁ y₂ ⟨y₁', h₁, h₁'⟩ ⟨y₂', h₂, h₂'⟩
          refine ⟨y₁' + y₂', add_mem h₁ h₂, ?_⟩
          rw [map_add, map_add, add_sub_add_comm]
          exact add_mem h₁' h₂'
      refine ⟨y', hy', sub_eq_zero.1 (Submodule.disjoint_def.1 (hG x) _ ?_ ?_)⟩
      · have hy'' := hf _ (Submodule.mem_map_of_mem hy')
        rw [sub_add_cancel] at hy''
        exact sub_mem hy'' hz
      · have h' := sub_mem hyz h
        rwa [sub_sub_sub_cancel_left] at h'
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun x => Submodule.disjoint_def.2 fun u hu hu' => ?_, eq_top_iff.2 fun u _ => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := hu
      obtain ⟨z', hz', hzz'⟩ := (iSup₂_le fun w hw => Submodule.map_mono (le_iSup₂
        (f := fun w (_ : w ≠ x) => (B.gradeE w).comap
          (LinearMap.ker C.shortComplex.g.hom).subtype) w hw) :
        _ ≤ Submodule.map (LinearMap.range C.shortComplex.moduleCatToCycles).mkQ _) hu'
      have hz'' : (z' : C.E) ∈ ⨆ (w) (_ : w ≠ x), B.gradeE w :=
        iSup₂_le (fun w hw => Submodule.comap_mono
          (le_iSup₂ (f := fun w (_ : w ≠ x) => B.gradeE w) w hw)) hz'
      obtain ⟨e, he⟩ := (Submodule.Quotient.eq _).1 hzz'
      have he' : C.differential.hom e = (z' : C.E) - z := congrArg Subtype.val he
      obtain ⟨e', -, he''⟩ := key B.isInternal_E.submodule_iSup_eq_top hE
        hdeg hz (y := -e) (by
          rw [map_neg, he', Submodule.subtype_apply, neg_sub, sub_sub_cancel_left]
          exact neg_mem hz'')
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨e', Subtype.ext he''⟩
    · obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ u
      have hz : (z : C.E) ∈ ⨆ w, B.gradeE w := by
        rw [B.isInternal_E.submodule_iSup_eq_top]; exact Submodule.mem_top
      obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.1 hz
      obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hs
      have hd (w : ℤ × ℤ) (hw : w ∈ s) : C.differential.hom (μ w) = 0 := by
        have hsum : ∑ u ∈ s, (μ (addRightEmbedding (c + b) u - (c + b)) : C.E) = z := by
          rw [← hμ]
          exact Finset.sum_congr rfl fun u _ => by
            rw [addRightEmbedding_apply, add_sub_cancel_right]
        have h : C.differential.hom (μ (w + (c + b) - (c + b))) = 0 :=
          (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 hE
            (s.map (addRightEmbedding (c + b))) (fun u => C.differential.hom (μ (u - (c + b))))
            (fun u _ => by
              have hu := hdeg _ (Submodule.mem_map_of_mem (μ (u - (c + b))).2)
              rwa [sub_add_cancel] at hu) (by
              rw [Finset.sum_map, ← map_sum, hsum]
              exact LinearMap.mem_ker.1 z.2)
            (w + (c + b)) (Finset.mem_map_of_mem _ hw)
        rwa [add_sub_cancel_right] at h
      classical
      let ν : ℤ × ℤ → LinearMap.ker C.shortComplex.g.hom := fun w =>
        if hw : w ∈ s then ⟨μ w, LinearMap.mem_ker.2 (hd w hw)⟩ else 0
      have hzν : z = ∑ w ∈ s, ν w := by
        refine Subtype.ext ?_
        rw [Submodule.coe_sum, ← hμ]
        exact Finset.sum_congr rfl fun w hw => by simp only [ν, dif_pos hw]
      rw [hzν, map_sum]
      refine Submodule.sum_mem _ fun w hw => Submodule.mem_iSup_of_mem w
        (Submodule.mem_map_of_mem ?_)
      simp only [ν, dif_pos hw, Submodule.mem_comap, Submodule.coe_subtype]
      exact (μ w).2
  map_i x := by
    rintro _ ⟨d, hd, rfl⟩
    exact B.map_i x (Submodule.mem_map_of_mem hd)
  map_j x := by
    have hJ (y : C.D) : C.derivedJ ⟨C.i.hom y, LinearMap.mem_range_self _ y⟩ = C.cyclesJ y := by
      rw [derivedJ, LinearMap.comp_apply]; erw [LinearMap.quotKerEquivRange_symm_apply_image]; rfl
    have key {A G : ℤ × ℤ → Submodule R C.D} (hA : iSup A = ⊤) (hG : iSupIndep G)
        {f : C.D →ₗ[R] C.D} {a : ℤ × ℤ} (hf : ∀ w, (A w).map f ≤ G (w + a)) {x : ℤ × ℤ}
        {y z : C.D} (hz : z ∈ G x) (hyz : f y - z ∈ ⨆ (w) (_ : w ≠ x), G w) :
        ∃ y' ∈ A (x - a), f y' = z := by
      obtain ⟨y', hy', h⟩ : ∃ y' ∈ A (x - a), f y - f y' ∈ ⨆ (w) (_ : w ≠ x), G w := by
        refine Submodule.iSup_induction A
          (motive := fun y => ∃ y' ∈ A (x - a), f y - f y' ∈ ⨆ (w) (_ : w ≠ x), G w)
          (by rw [hA]; exact Submodule.mem_top) (fun w y hy => ?_)
          ⟨0, zero_mem _, by rw [sub_self]; exact zero_mem _⟩ ?_
        · by_cases hw : w = x - a
          · exact ⟨y, hw ▸ hy, by rw [sub_self]; exact zero_mem _⟩
          · refine ⟨0, zero_mem _, ?_⟩
            rw [map_zero, sub_zero]
            exact Submodule.mem_iSup_of_mem (w + a) (Submodule.mem_iSup_of_mem
              (fun h => hw (eq_sub_of_add_eq h)) (hf w (Submodule.mem_map_of_mem hy)))
        · rintro y₁ y₂ ⟨y₁', h₁, h₁'⟩ ⟨y₂', h₂, h₂'⟩
          refine ⟨y₁' + y₂', add_mem h₁ h₂, ?_⟩
          rw [map_add, map_add, add_sub_add_comm]
          exact add_mem h₁' h₂'
      refine ⟨y', hy', sub_eq_zero.1 (Submodule.disjoint_def.1 (hG x) _ ?_ ?_)⟩
      · have hy'' := hf _ (Submodule.mem_map_of_mem hy')
        rw [sub_add_cancel] at hy''
        exact sub_mem hy'' hz
      · have h' := sub_mem hyz h
        rwa [sub_sub_sub_cancel_left] at h'
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨y, hy⟩ := d.2
    obtain ⟨y', hy', h⟩ := key B.isInternal_D.submodule_iSup_eq_top
      B.isInternal_D.submodule_iSupIndep B.map_i hd (y := y)
      ((congrArg (· ∈ ⨆ (w) (_ : w ≠ x), B.gradeD w)
        (show C.i.hom y - (LinearMap.range C.i.hom).subtype d = 0 from sub_eq_zero.2 hy)).mpr
        (zero_mem _))
    obtain rfl : d = ⟨C.i.hom y', LinearMap.mem_range_self _ y'⟩ :=
      (LinearMap.range C.i.hom).injective_subtype h.symm
    have hj := B.map_j _ (Submodule.mem_map_of_mem hy')
    rw [sub_add_eq_add_sub, add_sub_assoc] at hj
    exact ⟨⟨C.j.hom y', LinearMap.mem_ker.2 ((congrArg C.j.hom
      (C.exact_jk.apply_apply_eq_zero y')).trans (map_zero _))⟩, hj, (hJ y').symm⟩
  map_k x := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact B.map_k x (Submodule.mem_map_of_mem hz)

variable {C} in
/-- A bigrading with bidegrees `a`, `b`, `c`, read as one with bidegrees `a'`, `b'`, `c'` equal to
them: the same summands, with the degree conditions transported along the equalities. -/
def Bigrading.castDeg {a b c a' b' c' : ℤ × ℤ} (B : C.Bigrading a b c) (ha : a = a')
    (hb : b = b') (hc : c = c') : C.Bigrading a' b' c' where
  gradeD := B.gradeD
  gradeE := B.gradeE
  isInternal_D := B.isInternal_D
  isInternal_E := B.isInternal_E
  map_i := ha ▸ B.map_i
  map_j := hb ▸ B.map_j
  map_k := hc ▸ B.map_k

variable {C} in
/-- The bigrading that the derived couple `C^{(n+1)}` (where `C^{(1)} = C`) inherits from a standard
bigrading of `C` by `n` applications of `Bigrading.derived`: its maps `i`, `j`, `k` have bidegrees
`(1, -1)`, `(-n, n)`, `(-1, 0)`. For the page `r = n + 1` this reads `deg i^r = (1, -1)`,
`deg j^r = (-(r-1), r-1)`, `deg k^r = (-1, 0)`, so that `d^r = j^r k^r` sends `E^r_{p,q}` into
`E^r_{p-r,q+r-1}`.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.510.
See more: May, A primer on spectral sequences, §2, last paragraph; Miller, Lectures on Algebraic
Topology, Definition 63.1; Stacks Project, Tag 011R
Convention: the passage's last part only, the induced bigradings of the derived couples with their bidegrees, indexed by `n = r - 1`; the bigrading itself is `Bigrading`, its standard bidegrees `StandardBigrading`; the bidegree of `d^r` is a consequence drawn in the tests, not a datum. -/
def StandardBigrading.iter (B : C.StandardBigrading) :
    (n : ℕ) → (C.iterDerived n).Bigrading (1, -1) (-(n : ℤ), (n : ℤ)) (-1, 0)
  | 0 => B.castDeg rfl (Prod.ext (by rw [Nat.cast_zero, neg_zero]) (Nat.cast_zero).symm) rfl
  | n + 1 => (B.iter n).derived.castDeg rfl
      (Prod.ext (by rw [Prod.fst_sub, Nat.cast_succ]; ring)
        (by rw [Prod.snd_sub, Nat.cast_succ]; ring)) rfl

/-- `D^∞ = ⋂_{r ≥ 1} im(iʳ) ⊆ D`.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.7.
See more: May, A primer on spectral sequences, §7, (7.2).
Catalogue: ht-con-d-and-d0-of-an-exact-couple. -/
def dInfty : Submodule R C.D := ⨅ r : ℕ, LinearMap.range (C.i.hom ^ (r + 1))

/-- `D⁰ = ⋃_{r ≥ 1} ker(iʳ) ⊆ D` (an increasing union, so the supremum of submodules).
Original citation: May, Ponto, More Concise Algebraic Topology, §24.7.
See more: May, A primer on spectral sequences, §7, (7.2).
Catalogue: ht-con-d-and-d0-of-an-exact-couple. -/
def dZero : Submodule R C.D := ⨆ r : ℕ, LinearMap.ker (C.i.hom ^ (r + 1))

end ExactCouple

namespace ExactCouple

variable {R : Type u} [CommRing R] (C : ExactCouple.{u, v} R)

variable {C₁ C₂ : ExactCouple.{u, v} R}

/-- Condition `μ_n` on a pairing `φ : E₁ ⊗ E₂ ⟶ E` in `ModuleCat R` (the object `E₁ ⊗[R] E₂`, which
is `C₁.E ⊗ C₂.E` of the monoidal structure when `v = u`; `deg` any `ℤ`-indexed family of
submodules of `E₁`, the usual one when it is a grading): if `k₁x = i₁ⁿa`, `k₂y = i₂ⁿb` (`x` in
`deg m`), some `c` has `k(xy) = iⁿc`, `jc = j₁(a)y + (-1)ᵐ x j₂(b)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.4.
See more: May, A primer on spectral sequences, §4; Rognes, Spectral Sequences, 5.5.
Catalogue: ht-def-pairing-of-exact-couples. -/
def PairingConditionMu (φ : ModuleCat.of R (TensorProduct R C₁.E C₂.E) ⟶ C.E)
    (deg : ℤ → Submodule R C₁.E) (n : ℕ) : Prop :=
  ∀ (m : ℤ), ∀ x ∈ deg m, ∀ (y : C₂.E) (a : C₁.D) (b : C₂.D),
    C₁.k.hom x = (C₁.i.hom ^ n) a → C₂.k.hom y = (C₂.i.hom ^ n) b →
    ∃ c : C.D, C.k.hom (φ.hom (x ⊗ₜ[R] y)) = (C.i.hom ^ n) c ∧
      C.j.hom c = φ.hom (C₁.j.hom a ⊗ₜ[R] y) + (-1 : R) ^ m.natAbs • φ.hom (x ⊗ₜ[R] C₂.j.hom b)

/-- Condition `μ`: the pairing `φ : E₁ ⊗ E₂ ⟶ E` satisfies `μ_n` for every `n ≥ 0`.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.4.
See more: May, A primer on spectral sequences, §4 (condition μ_n, condition μ).
Catalogue: ht-def-pairing-of-exact-couples. -/
def PairingConditionMuAll (φ : ModuleCat.of R (TensorProduct R C₁.E C₂.E) ⟶ C.E)
    (deg : ℤ → Submodule R C₁.E) : Prop :=
  ∀ n : ℕ, C.PairingConditionMu φ deg n

variable (C₁) in
/-- The family of submodules of `E₁'` induced by a family `deg` of submodules of `E₁`: `deg' m` is
the set of classes `[x]` of the cycles `x ∈ deg m` (for `deg` a grading with `d₁` homogeneous, the
induced grading of `E₁' = H(E₁)`). It is the family with which the derived couples' condition
`μ_{n-1}` is read.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.4.
See more: May, A primer on spectral sequences, §4 (condition μ_n, condition μ).
Catalogue: ht-def-pairing-of-exact-couples. -/
def derivedGrade (deg : ℤ → Submodule R C₁.E) : ℤ → Submodule R C₁.derived.E := fun m =>
  ((deg m).comap (LinearMap.ker C₁.shortComplex.g.hom).subtype).map
    (LinearMap.range C₁.shortComplex.moduleCatToCycles).mkQ

variable {C} in
/-- The pairing `φ' : E₁' ⊗ E₂' ⟶ E'` of the derived couples induced by a pairing `φ` satisfying
`μ₀`, `[x] ⊗ [y] ↦ [φ(x ⊗ y)]`. It is well defined when `deg` is an internal grading of `E₁`
(`DirectSum.IsInternal deg`) and `d₁ = j₁k₁` is homogeneous of some degree `s`: then `μ₀` is the
Leibniz formula, a cycle of `E₁` is a sum of homogeneous cycles, and `φ` maps cycles to cycles
and a cycle times a boundary (either way round) to a boundary.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.4.
See more: May, A primer on spectral sequences, §4 (condition μ_n, condition μ).
Catalogue: ht-def-pairing-of-exact-couples. -/
def PairingConditionMu.derivedPairing {φ : ModuleCat.of R (TensorProduct R C₁.E C₂.E) ⟶ C.E}
    {deg : ℤ → Submodule R C₁.E} (h : C.PairingConditionMu φ deg 0)
    (hdeg : DirectSum.IsInternal deg) {s : ℤ}
    (hd : ∀ m, (deg m).map C₁.differential.hom ≤ deg (m + s)) :
    ModuleCat.of R (TensorProduct R C₁.derived.E C₂.derived.E) ⟶ C.derived.E :=
  have hL (m : ℤ) (x : C₁.E) (hx : x ∈ deg m) (y : C₂.E) :
      C.differential.hom (φ.hom (x ⊗ₜ[R] y)) = φ.hom (C₁.differential.hom x ⊗ₜ[R] y) +
        (-1 : R) ^ m.natAbs • φ.hom (x ⊗ₜ[R] C₂.differential.hom y) := by
    obtain ⟨c, hc, hc'⟩ := h m x hx y (C₁.k.hom x) (C₂.k.hom y)
      (by rw [pow_zero, Module.End.one_apply]) (by rw [pow_zero, Module.End.one_apply])
    rw [pow_zero, Module.End.one_apply] at hc
    show C.j.hom (C.k.hom (φ.hom (x ⊗ₜ[R] y))) = φ.hom (C₁.j.hom (C₁.k.hom x) ⊗ₜ[R] y) +
      (-1 : R) ^ m.natAbs • φ.hom (x ⊗ₜ[R] C₂.j.hom (C₂.k.hom y))
    rw [hc, hc']
  have hA (x : C₁.E) (y : C₂.E) (hy : C₂.differential.hom y = 0) :
      C.differential.hom (φ.hom (x ⊗ₜ[R] y)) = φ.hom (C₁.differential.hom x ⊗ₜ[R] y) := by
    refine Submodule.iSup_induction deg (motive := fun x => C.differential.hom (φ.hom
        (x ⊗ₜ[R] y)) = φ.hom (C₁.differential.hom x ⊗ₜ[R] y))
      (by rw [hdeg.submodule_iSup_eq_top]; exact Submodule.mem_top) (fun m x hx => ?_)
      (by rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero, TensorProduct.zero_tmul,
        map_zero]) fun x₁ x₂ h₁ h₂ => ?_
    · rw [hL m x hx y, hy, TensorProduct.tmul_zero, map_zero, smul_zero, add_zero]
    · rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂, map_add, TensorProduct.add_tmul,
        map_add]
  have hB (x : C₁.E) (hx : C₁.differential.hom x = 0) (y : C₂.E) :
      φ.hom (x ⊗ₜ[R] C₂.differential.hom y) ∈ LinearMap.range C.differential.hom := by
    have hx' : x ∈ ⨆ m, deg m := by rw [hdeg.submodule_iSup_eq_top]; exact Submodule.mem_top
    obtain ⟨t, ht⟩ := Submodule.mem_iSup_iff_exists_finset.1 hx'
    obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 ht
    have hdμ (m : ℤ) (hm : m ∈ t) : C₁.differential.hom (μ m) = 0 := by
      have hsum : ∑ n ∈ t, (μ (addRightEmbedding s n - s) : C₁.E) = x := by
        rw [← hμ]
        exact Finset.sum_congr rfl fun n _ => by rw [addRightEmbedding_apply, add_sub_cancel_right]
      have h0 : C₁.differential.hom (μ (m + s - s)) = 0 :=
        (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 hdeg.submodule_iSupIndep
          (t.map (addRightEmbedding s)) (fun n => C₁.differential.hom (μ (n - s)))
          (fun n _ => by
            have hn := hd _ (Submodule.mem_map_of_mem (μ (n - s)).2)
            rwa [sub_add_cancel] at hn) (by rw [Finset.sum_map, ← map_sum, hsum, hx])
          (m + s) (Finset.mem_map_of_mem _ hm)
      rwa [add_sub_cancel_right] at h0
    rw [← hμ, TensorProduct.sum_tmul, map_sum]
    refine Submodule.sum_mem _ fun m hm => ⟨(-1 : R) ^ m.natAbs • φ.hom ((μ m : C₁.E) ⊗ₜ[R] y), ?_⟩
    rw [map_smul, hL m _ (μ m).2 y, hdμ m hm, TensorProduct.zero_tmul, map_zero, zero_add,
      smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  have hZ (x : LinearMap.ker C₁.shortComplex.g.hom) (y : LinearMap.ker C₂.shortComplex.g.hom) :
      φ.hom ((x : C₁.E) ⊗ₜ[R] (y : C₂.E)) ∈ LinearMap.ker C.shortComplex.g.hom := by
    refine LinearMap.mem_ker.2 ?_
    show C.differential.hom _ = 0
    rw [hA _ _ (LinearMap.mem_ker.1 y.2), show C₁.differential.hom x = 0 from
      LinearMap.mem_ker.1 x.2, TensorProduct.zero_tmul, map_zero]
  let ψ : LinearMap.ker C₁.shortComplex.g.hom →ₗ[R] LinearMap.ker C₂.shortComplex.g.hom →ₗ[R]
      C.derivedE := LinearMap.mk₂ R
    (fun x y => (LinearMap.range C.shortComplex.moduleCatToCycles).mkQ ⟨_, hZ x y⟩)
    (fun x₁ x₂ y => by
      rw [← map_add]; congr 1; exact Subtype.ext (by
        show φ.hom (((x₁ : C₁.E) + x₂) ⊗ₜ[R] (y : C₂.E)) = _
        rw [TensorProduct.add_tmul, map_add]; rfl))
    (fun r x y => by
      rw [← map_smul]; congr 1; exact Subtype.ext (by
        show φ.hom ((r • (x : C₁.E)) ⊗ₜ[R] (y : C₂.E)) = _
        rw [← TensorProduct.smul_tmul', map_smul]; rfl))
    (fun x y₁ y₂ => by
      rw [← map_add]; congr 1; exact Subtype.ext (by
        show φ.hom ((x : C₁.E) ⊗ₜ[R] ((y₁ : C₂.E) + y₂)) = _
        rw [TensorProduct.tmul_add, map_add]; rfl))
    (fun r x y => by
      rw [← map_smul]; congr 1; exact Subtype.ext (by
        show φ.hom ((x : C₁.E) ⊗ₜ[R] (r • (y : C₂.E))) = _
        rw [TensorProduct.tmul_smul, map_smul]; rfl))
  let ψ₂ : C₂.derivedE →ₗ[R] LinearMap.ker C₁.shortComplex.g.hom →ₗ[R] C.derivedE :=
    (LinearMap.range C₂.shortComplex.moduleCatToCycles).liftQ ψ.flip <| by
      rintro _ ⟨y, rfl⟩
      refine LinearMap.mem_ker.2 (LinearMap.ext fun x => ?_)
      obtain ⟨e, he⟩ := hB x (LinearMap.mem_ker.1 x.2) y
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨e, Subtype.ext he⟩
  let ψ₁ : C₁.derivedE →ₗ[R] C₂.derivedE →ₗ[R] C.derivedE :=
    (LinearMap.range C₁.shortComplex.moduleCatToCycles).liftQ ψ₂.flip <| by
      rintro _ ⟨x, rfl⟩
      refine LinearMap.mem_ker.2 (LinearMap.ext fun w => ?_)
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ w
      exact (Submodule.Quotient.mk_eq_zero _).2
        ⟨φ.hom (x ⊗ₜ[R] (y : C₂.E)), Subtype.ext (hA x y (LinearMap.mem_ker.1 y.2))⟩
  ModuleCat.ofHom (TensorProduct.lift ψ₁)

end ExactCouple
