import Canon.Algebra.Homology.SpectralSequence.ExactCouple
import Canon.Algebra.Homology.SpectralSequence.Filtered.Homology
import Canon.Algebra.Homology.TensorProduct
import Canon.Algebra.Homology.ChainComplex.Hom
import Canon.Algebra.Module.GradedModule.Filtration.Decreasing
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.Single
import Mathlib.LinearAlgebra.DFinsupp

open CategoryTheory CochainComplex.HomComplex

open scoped DirectSum

universe u

noncomputable section

namespace ExactCouple.Bigrading

variable {R : Type u} [Ring R] {C : ExactCouple.{u, u} R}

/-- The same bigrading, its bidegrees rewritten along equalities: `Bigrading.castDeg`, under the
name that the Atiyah–Hirzebruch construction uses.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 482.
See more: May, A primer on spectral sequences, §3, (3.1) and after.
Catalogue: ht-con-spectral-sequence-of-a-filtered-complex. -/
abbrev congrDeg {a b c a' b' c' : ℤ × ℤ} (B : C.Bigrading a b c) (ha : a = a') (hb : b = b')
    (hc : c = c') : C.Bigrading a' b' c' :=
  B.castDeg ha hb hc

/-- The opposite bigrading `D'_x = D_{-x}`, `E'_x = E_{-x}`, with the bidegrees negated: the
cohomological relabelling `E_r^{p,q} = E^r_{-p,-q}`.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.3.
See more: May, A primer on spectral sequences, §3, before Theorem 3.3; Miller, Lectures on Algebraic
Topology.
Catalogue: ht-con-spectral-sequence-of-a-filtered-cochain-complex. -/
def neg {a b c : ℤ × ℤ} (B : C.Bigrading a b c) : C.Bigrading (-a) (-b) (-c) :=
  have hneg {M : Type u} [AddCommGroup M] [Module R M] {G : ℤ × ℤ → Submodule R M}
      (h : DirectSum.IsInternal G) : DirectSum.IsInternal fun x => G (-x) := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
    exact ⟨h.1.comp (f := fun x : ℤ × ℤ => -x) neg_injective,
      (neg_surjective.iSup_comp G).trans h.2⟩
  { gradeD x := B.gradeD (-x)
    gradeE x := B.gradeE (-x)
    isInternal_D := hneg B.isInternal_D
    isInternal_E := hneg B.isInternal_E
    map_i x := by rw [neg_add, neg_neg]; exact B.map_i (-x)
    map_j x := by rw [neg_add, neg_neg]; exact B.map_j (-x)
    map_k x := by rw [neg_add, neg_neg]; exact B.map_k (-x) }

end ExactCouple.Bigrading

namespace ChainComplex

section Ring

variable {R : Type u} [Ring R]

namespace Filtration

variable {A : ChainComplex (ModuleCat.{u} R) ℤ} (F : A.Filtration)

/-- The quotient map `j : F_pA → E⁰_pA` of chain complexes.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 482.
See more: May, A primer on spectral sequences, §3, (3.1) and after; Cohen, Bundles, Manifolds, and
Homotopy.
Catalogue: ht-con-exact-couple-of-a-filtered-complex. -/
def π (p : ℤ) : F.subcomplex p ⟶ F.gr p where
  f _ := ModuleCat.ofHom (Submodule.mkQ _)
  comm' _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- The sequence `0 → F_{p-1}A → F_pA → E⁰_pA → 0` of chain complexes (inclusion, quotient
map).
Original citation: May, Ponto, More Concise Algebraic Topology, p. 482.
See more: May, A primer on spectral sequences, §3, (3.1) and after; Cohen, Bundles, Manifolds, and
Homotopy.
Catalogue: ht-con-exact-couple-of-a-filtered-complex. -/
def shortComplex (p : ℤ) : ShortComplex (ChainComplex (ModuleCat.{u} R) ℤ) :=
  ShortComplex.mk (F.incl (by omega : p - 1 ≤ p)) (F.π p)
    (HomologicalComplex.hom_ext _ _ fun _ =>
      ModuleCat.hom_ext (LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero _).2 x.2))

/-- The exact couple of a filtered complex: `D = ⨁_{(p,n)} H_n(F_pA)`,
`E = ⨁_{(p,n)} H_n(E⁰_pA)`, with `i : H_n(F_{p-1}A) → H_n(F_pA)`,
`j : H_n(F_pA) → H_n(E⁰_pA)` induced by inclusion and quotient, and
`k : H_n(E⁰_pA) → H_{n-1}(F_{p-1}A)` the connecting map. Bidegrees in `(p, q)`, `q = n - p`:
`(1, -1)`, `(0, 0)`, `(-1, 0)` (`standardBigrading`).
Original citation: May, Ponto, More Concise Algebraic Topology, p. 482.
See more: May, A primer on spectral sequences, §3, (3.1) and after; Cohen, Bundles, Manifolds, and
Homotopy.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.3.
See more: May, A primer on spectral sequences, §3, after (3.1); §2, last paragraph; Cohen, Bundles,
Manifolds, and Homotopy.
Catalogue: ht-con-exact-couple-of-a-filtered-complex. -/
def exactCouple : ExactCouple.{u, u} R :=
  have hS (p : ℤ) : (F.shortComplex p).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
      { exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).2
          ((Submodule.range_inclusion _ _ (F.mono (by omega : p - 1 ≤ p) n)).trans
            (Submodule.ker_mkQ _).symm)
        mono_f := (ModuleCat.mono_iff_injective _).2
          (Submodule.inclusion_injective (F.mono (by omega : p - 1 ≤ p) n))
        epi_g := (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _) }
  have hex {X₁ X₂ X₃ : ModuleCat.{u} R} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃}
      {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).Exact) : Function.Exact f.hom g.hom :=
    LinearMap.exact_iff.2 ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 h).symm
  have hsum {M N P : ℤ × ℤ → Type u} [∀ x, AddCommGroup (M x)] [∀ x, Module R (M x)]
      [∀ x, AddCommGroup (N x)] [∀ x, Module R (N x)] [∀ x, AddCommGroup (P x)]
      [∀ x, Module R (P x)] (f : ∀ x, M x →ₗ[R] N x) (g : ∀ x, N x →ₗ[R] P x)
      (h : ∀ x, Function.Exact (f x) (g x)) :
      Function.Exact (DirectSum.lmap f) (DirectSum.lmap g) := by
    refine LinearMap.exact_iff.2 ?_
    show LinearMap.ker (DFinsupp.mapRange.linearMap g) =
      LinearMap.range (DFinsupp.mapRange.linearMap f)
    rw [DFinsupp.ker_mapRangeLinearMap, DFinsupp.range_mapRangeLinearMap,
      show (fun x => LinearMap.ker (g x)) = fun x => LinearMap.range (f x) from
        funext fun x => (h x).linearMap_ker_eq]
  let e₁ : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun x => (x.1 + 1, x.2), fun x => (x.1 - 1, x.2),
    fun _ => by simp only [add_sub_cancel_right, Prod.mk.eta],
    fun _ => by simp only [sub_add_cancel, Prod.mk.eta]⟩
  let e₂ : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun x => (x.1 + 1, x.2 + 1), fun x => (x.1 - 1, x.2 - 1),
      fun _ => by simp only [add_sub_cancel_right, Prod.mk.eta],
      fun _ => by simp only [sub_add_cancel, Prod.mk.eta]⟩
  let L₁ := DirectSum.lequivCongrLeft R
    (M := fun x : ℤ × ℤ => ((F.subcomplex x.1).homology x.2 : Type u)) e₁
  let L₂ := DirectSum.lequivCongrLeft R
    (M := fun x : ℤ × ℤ => ((F.subcomplex x.1).homology x.2 : Type u)) e₂
  let a := fun z : ℤ × ℤ =>
    (HomologicalComplex.homologyMap (F.incl (by omega : z.1 - 1 ≤ z.1)) z.2).hom
  let c := fun z : ℤ × ℤ => ((hS z.1).δ z.2 (z.2 - 1) (Int.sub_add_cancel z.2 1)).hom
  { D := ModuleCat.of R (⨁ x : ℤ × ℤ, (F.subcomplex x.1).homology x.2)
    E := ModuleCat.of R (⨁ x : ℤ × ℤ, (F.gr x.1).homology x.2)
    i := ModuleCat.ofHom (DirectSum.lmap a ∘ₗ L₁.toLinearMap)
    j := ModuleCat.ofHom
      (DirectSum.lmap fun z => (HomologicalComplex.homologyMap (F.π z.1) z.2).hom)
    k := ModuleCat.ofHom (L₂.symm.toLinearMap ∘ₗ DirectSum.lmap c)
    exact_ij := LinearEquiv.precomp_exact_iff_exact.2
      (hsum _ _ fun z => hex ((hS z.1).homology_exact₂ z.2))
    exact_jk := LinearEquiv.postcomp_exact_iff_exact.2
      (hsum _ _ fun z =>
        hex ((hS z.1).homology_exact₃ z.2 (z.2 - 1) (Int.sub_add_cancel z.2 1)))
    exact_ki := by
      let e₃ : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun x => (x.1, x.2 + 1), fun x => (x.1, x.2 - 1),
        fun _ => by simp only [add_sub_cancel_right, Prod.mk.eta],
        fun _ => by simp only [sub_add_cancel, Prod.mk.eta]⟩
      let L₃ := DirectSum.lequivCongrLeft R
        (M := fun x : ℤ × ℤ => ((F.subcomplex x.1).homology x.2 : Type u)) e₃
      have e : DirectSum.lmap a ∘ₗ L₁.toLinearMap = L₃.symm.toLinearMap ∘ₗ
          DirectSum.lmap (fun z : ℤ × ℤ => a (z.1, z.2 - 1)) ∘ₗ L₂.toLinearMap := by
        refine LinearMap.ext fun y => ?_
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [LinearEquiv.eq_symm_apply]
        exact DFinsupp.ext fun _ => rfl
      show Function.Exact (L₂.symm.toLinearMap ∘ₗ DirectSum.lmap c)
        (DirectSum.lmap a ∘ₗ L₁.toLinearMap)
      rw [e, ← LinearMap.comp_assoc]
      exact (LinearEquiv.conj_symm_exact_iff_exact _ _ L₂).2
        (LinearEquiv.postcomp_exact_iff_exact.2 (hsum _ _ fun z =>
          hex ((hS z.1).homology_exact₁ z.2 (z.2 - 1) (Int.sub_add_cancel z.2 1)))) }

/-- The bigraded exact couple `⟨D¹, E¹; i_*, j_*, k⟩` of a filtered chain complex of modules
over a ring: the standard bigrading of `F.exactCouple`, in which `D¹_{p,q} = H_{p+q}(F_pA)` and
`E¹_{p,q} = H_{p+q}(F_pA/F_{p-1}A)`. The maps `i_* : D¹_{p-1,q+1} → D¹_{p,q}` and
`j_* : D¹_{p,q} → E¹_{p,q}` induced by the inclusion and the quotient map, and the connecting
map `k : E¹_{p,q} → D¹_{p-1,q}`, have bidegrees `(1, -1)`, `(0, 0)` and `(-1, 0)`.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.510.
See more: May, A primer on spectral sequences, §3, after (3.1)
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.511.
See more: May, A primer on spectral sequences, §3, after (3.1)
Original citation: May, Ponto, More Concise Algebraic Topology, p. 482.
See more: May, A primer on spectral sequences, §3, (3.1) and after; Cohen, Bundles, Manifolds, and
Homotopy.
Catalogue: ht-con-exact-couple-of-a-filtered-complex.
Convention: `D` and `E` are the direct sums of the modules `H_n(F_pA)` and `H_n(E⁰_pA)` over all pairs `(p, n)` of a filtration degree and a total degree; the summand at `(p, n)` has bidegree `(p, q)` with `q = n - p`. -/
def standardBigrading : F.exactCouple.StandardBigrading :=
  have hmem {M : ℤ × ℤ → Type u} [∀ x, AddCommGroup (M x)] [∀ x, Module R (M x)]
      (i : ℤ × ℤ) (y : ⨁ x, M x) :
      y ∈ LinearMap.range (DirectSum.lof R (ℤ × ℤ) M i) ↔ ∀ j ≠ i, y j = 0 := by
    refine ⟨?_, fun h => ⟨y i, DFinsupp.ext fun j => ?_⟩⟩
    · rintro ⟨z, rfl⟩ j hj
      exact DFinsupp.single_eq_of_ne hj
    · by_cases hj : j = i
      · subst hj; exact DFinsupp.single_eq_same
      · exact (DFinsupp.single_eq_of_ne hj).trans (h j hj).symm
  have hint {M : ℤ × ℤ → Type u} [∀ x, AddCommGroup (M x)] [∀ x, Module R (M x)] :
      DirectSum.IsInternal fun x : ℤ × ℤ =>
        LinearMap.range (DirectSum.lof R (ℤ × ℤ) M (x.1, x.1 + x.2)) := by
    have h0 : iSupIndep fun x => LinearMap.range (DirectSum.lof R (ℤ × ℤ) M x) := by
      refine iSupIndep_def.2 fun i => Submodule.disjoint_def.2 fun y hy hy' => ?_
      have hc : y ∈ LinearMap.ker (DirectSum.component R (ℤ × ℤ) M i) :=
        (iSup₂_le fun j hj => by
          rintro _ ⟨z, rfl⟩
          exact DFinsupp.single_eq_of_ne (Ne.symm hj) :
          _ ≤ LinearMap.ker (DirectSum.component R (ℤ × ℤ) M i)) hy'
      refine DFinsupp.ext fun j => ?_
      by_cases hj : j = i
      · subst hj; exact hc
      · exact (hmem i y).1 hy j hj
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨h0.comp (f := fun x : ℤ × ℤ => (x.1, x.1 + x.2)) fun x y h => ?_,
      (Function.Surjective.iSup_comp (f := fun x : ℤ × ℤ => (x.1, x.1 + x.2))
        (fun y => ⟨(y.1, y.2 - y.1), by simp only [add_sub_cancel, Prod.mk.eta]⟩)
          fun x => LinearMap.range (DirectSum.lof R (ℤ × ℤ) M x)).trans
        DFinsupp.iSup_range_lsingle⟩
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)
  have hlof {M : ℤ × ℤ → Type u} [∀ x, AddCommGroup (M x)] [∀ x, Module R (M x)]
      {i i' : ℤ × ℤ} (h : i' = i) (z : M i') : DirectSum.lof R (ℤ × ℤ) M i' z ∈
        LinearMap.range (DirectSum.lof R (ℤ × ℤ) M i) := by
    subst h; exact LinearMap.mem_range_self _ z
  { gradeD x := LinearMap.range (DirectSum.lof R (ℤ × ℤ)
      (fun z => ((F.subcomplex z.1).homology z.2 : Type u)) (x.1, x.1 + x.2))
    gradeE x := LinearMap.range (DirectSum.lof R (ℤ × ℤ)
      (fun z => ((F.gr z.1).homology z.2 : Type u)) (x.1, x.1 + x.2))
    isInternal_D := hint
    isInternal_E := hint
    map_i x := by
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      erw [ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearEquiv.coe_coe,
        DirectSum.lequivCongrLeft_lof (R := R)
          (M := fun z : ℤ × ℤ => ((F.subcomplex z.1).homology z.2 : Type u))
          (e := ⟨fun x => (x.1 + 1, x.2), fun x => (x.1 - 1, x.2),
            fun _ => by simp only [add_sub_cancel_right, Prod.mk.eta],
            fun _ => by simp only [sub_add_cancel, Prod.mk.eta]⟩)
          (k := (x.1 + 1, x.1 + x.2))
          (by simp only [Equiv.symm_mk, Equiv.coe_fn_mk, add_sub_cancel_right]) z _ rfl,
        DirectSum.lmap_lof]
      exact hlof (Prod.ext (by simp only [Int.reduceNeg, Prod.fst_add])
        (by simp only [Int.reduceNeg, Prod.fst_add, Prod.snd_add]; omega)) _
    map_j x := by
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      erw [ModuleCat.hom_ofHom, DirectSum.lmap_lof]
      exact hlof (Prod.ext (by simp only [Prod.fst_add, add_zero])
        (by simp only [Prod.fst_add, add_zero, Prod.snd_add])) _
    map_k x := by
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      erw [ModuleCat.hom_ofHom, LinearMap.comp_apply, DirectSum.lmap_lof, LinearEquiv.coe_coe,
        DirectSum.lequivCongrLeft_symm_lof]
      exact hlof (Prod.ext
        (by simp only [Equiv.symm_mk, Equiv.coe_fn_mk, Int.reduceNeg, Prod.fst_add]; omega)
        (by
          simp only [Equiv.symm_mk, Equiv.coe_fn_mk, Int.reduceNeg, Prod.fst_add, Prod.snd_add,
            add_zero]
          omega)) _ }

/-- The bigrading of the page `E^{n+1}` of the spectral sequence of a filtered chain complex:
the bigrading that the `n`-fold derived couple of `F.exactCouple` inherits from the standard one
(`ExactCouple.StandardBigrading.iter`). In it `deg i = (1, -1)`, `deg j = (-n, n)` and
`deg k = (-1, 0)`, so that `d^{n+1} = jk` has bidegree `(-(n+1), n)`; the summand `E^{n+1}_{p,q}`
is `(F.pageBigrading n).gradeE (p, q)`, and page `n + 1` of `F.exactCouple.spectralSequence` is
the page complex of `F.exactCouple.iterDerived n`.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 482.
See more: May, A primer on spectral sequences, §3, (3.1) and after.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.3.
See more: May, A primer on spectral sequences, §3, after (3.1); §2, last paragraph; Cohen, Bundles,
Manifolds, and Homotopy.
Catalogue: ht-con-spectral-sequence-of-a-filtered-complex. -/
def pageBigrading (n : ℕ) :
    (F.exactCouple.iterDerived n).Bigrading (1, -1) (-(n : ℤ), (n : ℤ)) (-1, 0) :=
  F.standardBigrading.iter n

end Filtration

end Ring

variable {R : Type u} [CommRing R]

namespace Filtration

variable {A : ChainComplex (ModuleCat.{u} R) ℤ} (F : A.Filtration)

/-- The filtration `F_p(A ⊗ B) = Σ_{i+j=p} im(F_iA ⊗ F_jB → A ⊗ B)` of the underlying graded
module `(A ⊗ B)_n = ⨁_{k+l=n} A_k ⊗ B_l` of the tensor product of filtered chain complexes. This
is the graded-module part only: it carries no differential. The sum is not direct in general:
for `i + j = p` the images of `F_iA ⊗ F_jB` and `F_{i+1}A ⊗ F_{j-1}B` both contain that of
`F_iA ⊗ F_{j-1}B`.
The filtered chain complex is `ChainComplex.Filtration.tensorObj`, whose pieces correspond to
these under the degreewise isomorphism `(A ⊗ B)_n ≅ ⨁_{k+l=n} A_k ⊗ B_l`; the spectral sequence
`E^r(A ⊗ B)` is that of `tensorObj`.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.4.
See more: May, A primer on spectral sequences, §4, after Example 4.3.
Catalogue: ht-con-filtration-of-the-tensor-product-of-filtered-complexes. -/
def tensor {B : ChainComplex (ModuleCat.{u} R) ℤ} (G : B.Filtration) :
    GradedModule.Filtration R (GradedModule.Tensor R (fun n => A.X n) (fun n => B.X n)) :=
  GradedModule.Filtration.tensor ⟨F.piece, F.mono⟩ ⟨G.piece, G.mono⟩

/-- The filtration `F_p(A ⊗ B) = Σ_{i+j=p} im(F_iA ⊗ G_jB → A ⊗ B)` of the tensor product
chain complex `A ⊗ B` (Mathlib's `HomologicalComplex.tensorObj`, with the signs
`ComplexShape.tensorSignsDownInt`): the sum of the images of the tensor products of the
inclusions `F_iA → A` and `G_jB → B`. Each image is that of a chain map, so `F_p(A ⊗ B)` is a
subcomplex.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.4.
See more: May, A primer on spectral sequences, §4, after Example 4.3.
Catalogue: ht-con-filtration-of-the-tensor-product-of-filtered-complexes. -/
def tensorObj {B : ChainComplex (ModuleCat.{u} R) ℤ} (G : B.Filtration) :
    ChainComplex.Filtration (HomologicalComplex.tensorObj A B) where
  piece p n := ⨆ ij : {ij : ℤ × ℤ // ij.1 + ij.2 = p},
    LinearMap.range ((HomologicalComplex.tensorHom (F.ι ij.1.1) (G.ι ij.1.2)).f n).hom
  mono p q h n := iSup_le fun ij => by
    have e : F.ι ij.1.1 = F.incl (by omega : ij.1.1 ≤ ij.1.1 + (q - p)) ≫ F.ι _ :=
      HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    have e' : (HomologicalComplex.tensorHom (F.ι ij.1.1) (G.ι ij.1.2)).f n =
        (HomologicalComplex.tensorHom (F.incl (by omega : ij.1.1 ≤ ij.1.1 + (q - p)))
          (𝟙 (G.subcomplex ij.1.2))).f n ≫
        (HomologicalComplex.tensorHom (F.ι (ij.1.1 + (q - p))) (G.ι ij.1.2)).f n := by
      refine HomologicalComplex.mapBifunctor.hom_ext fun k l h => ?_
      simp only [MonoidalCategory.curriedTensor_obj_obj, e, HomologicalComplex.ι_mapBifunctorMap,
        HomologicalComplex.comp_f, Functor.map_comp, NatTrans.comp_app,
        MonoidalCategory.curriedTensor_map_app, MonoidalCategory.curriedTensor_obj_map,
        Category.assoc, HomologicalComplex.ι_mapBifunctorMap_assoc, HomologicalComplex.id_f,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    refine le_trans ?_ (le_iSup _ ⟨(ij.1.1 + (q - p), ij.1.2), by have := ij.2; omega⟩)
    rw [e', ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _
  map_d p i j x hx := by
    refine Submodule.iSup_induction (fun ij : {ij : ℤ × ℤ // ij.1 + ij.2 = p} =>
      LinearMap.range ((HomologicalComplex.tensorHom (F.ι ij.1.1) (G.ι ij.1.2)).f i).hom)
      (motive := fun x => ((HomologicalComplex.tensorObj A B).d i j).hom x ∈
        ⨆ ij : {ij : ℤ × ℤ // ij.1 + ij.2 = p},
          LinearMap.range ((HomologicalComplex.tensorHom (F.ι ij.1.1) (G.ι ij.1.2)).f j).hom)
      hx ?_ ?_ ?_
    · rintro ij _ ⟨y, rfl⟩
      refine Submodule.mem_iSup_of_mem ij ⟨((HomologicalComplex.tensorObj (F.subcomplex ij.1.1)
        (G.subcomplex ij.1.2)).d i j).hom y, ?_⟩
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← LinearMap.comp_apply,
        ← ModuleCat.hom_comp, HomologicalComplex.Hom.comm]
    · rw [map_zero]; exact zero_mem _
    · intro x y hx hy; rw [map_add]; exact add_mem hx hy

end Filtration

/-- The dual cochain complex `A* = Hom(A, R)`, `(A*)^n = Hom_R(A_n, R)`: the cochain regrading
of May–Ponto's internal Hom complex into `R` concentrated in degree `0`.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.3.
See more: May, A primer on spectral sequences, §3, last paragraph; Friedl, Algebraic topology I-VI;
Gathmann, Algebraic Topology of Smooth Manifolds.
Catalogue: ht-con-dual-spectral-sequence. -/
def dual (A : ChainComplex (ModuleCat.{u} R) ℤ) : CochainComplex (ModuleCat.{u} R) ℤ :=
  (cochainComplexEquivalence (ModuleCat.{u} R)).functor.obj (internalHom A
    ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℤ) 0).obj
      (ModuleCat.of R R)))

end ChainComplex

namespace CochainComplex

variable {R : Type u} [Ring R]

/-- A decreasing filtration `⋯ ⊇ F^pA ⊇ F^{p+1}A ⊇ ⋯` (`p ∈ ℤ`) of a `ℤ`-graded
cochain complex (`δ : A^n → A^{n+1}`) by subcomplexes; `piece p n` is `(F^pA)^n`.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.3.
See more: May, A primer on spectral sequences, §3, before Theorem 3.3; Sharifi, Homological Algebra,
Definition 4.2.1; Miller, Lectures on Algebraic Topology.
Catalogue: ht-con-spectral-sequence-of-a-filtered-cochain-complex. -/
structure DecreasingFiltration (A : CochainComplex (ModuleCat.{u} R) ℤ) extends
    GradedModule.DecreasingFiltration R (fun n => A.X n) where
  /-- Each `F^pA` is a subcomplex: `δ((F^pA)^i) ⊆ (F^pA)^j`. -/
  map_d : ∀ p i j, ∀ x ∈ piece p i, (A.d i j).hom x ∈ piece p j

namespace DecreasingFiltration

variable {A : CochainComplex (ModuleCat.{u} R) ℤ} (F : A.DecreasingFiltration)

/-- The homological regrading of a decreasingly filtered cochain complex: `A_n = A^{-n}` and
`F_pA = F^{-p}A`, an increasingly filtered chain complex.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.3.
See more: May, A primer on spectral sequences, §3, before Theorem 3.3; Sharifi, Homological Algebra,
Definition 4.2.1; Miller, Lectures on Algebraic Topology.
Catalogue: ht-con-spectral-sequence-of-a-filtered-cochain-complex. -/
def toChain :
    ((ChainComplex.cochainComplexEquivalence (ModuleCat.{u} R)).inverse.obj A).Filtration where
  piece p n := F.piece (-p) (-n)
  mono _ _ h n := F.anti (neg_le_neg h) (-n)
  map_d p i j := F.map_d (-p) (-i) (-j)

/-- The cohomological bigrading of the page `E_{n+1}` of a decreasingly filtered cochain complex:
`E_{n+1}^{p,q} = E^{n+1}_{-p,-q}` of the homological regrading (`toChain`), with
`deg i = (-1, 1)`, `deg j = (n, -n)`, `deg k = (1, 0)`, so that `d_{n+1}` has bidegree
`(n+1, -n)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.3.
See more: May, A primer on spectral sequences, §3, before Theorem 3.3; Sharifi, Homological Algebra,
Definition 4.2.1; Miller, Lectures on Algebraic Topology.
Catalogue: ht-con-spectral-sequence-of-a-filtered-cochain-complex. -/
def pageBigrading (n : ℕ) :
    (F.toChain.exactCouple.iterDerived n).Bigrading (-1, 1) ((n : ℤ), -(n : ℤ)) (1, 0) :=
  (F.toChain.pageBigrading n).neg.castDeg rfl (by simp only [Prod.neg_mk, neg_neg]) rfl

end DecreasingFiltration

end CochainComplex

namespace ChainComplex.Filtration

variable {R : Type u} [CommRing R] {A : ChainComplex (ModuleCat.{u} R) ℤ} (F : A.Filtration)

/-- The `R`-submodule of cochains `A → R` of degree `m` (Mathlib's cochains between the
cohomological regradings) whose components vanish on `F_{p-1}A`: the degree `m` part of
`Hom(A/F_{p-1}A, R)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.3.
See more: May, A primer on spectral sequences, §3, last paragraph; Miller, Lectures on Algebraic
Topology.
Catalogue: ht-con-dual-spectral-sequence. -/
def dualPiece (p m : ℤ) : Submodule R (Cochain
    ((cochainComplexEquivalence (ModuleCat.{u} R)).functor.obj A)
    ((cochainComplexEquivalence (ModuleCat.{u} R)).functor.obj
      ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℤ) 0).obj
        (ModuleCat.of R R))) m) where
  carrier := {z | ∀ a b h,
    ∀ x : ((cochainComplexEquivalence (ModuleCat.{u} R)).functor.obj A).X a,
      x ∈ F.piece (p - 1) (-a) → (z.v a b h).hom x = 0}
  add_mem' {z₁ z₂} h₁ h₂ a b h x hx := by
    change (z₁.v a b h).hom x + (z₂.v a b h).hom x = 0
    rw [h₁ a b h x hx, h₂ a b h x hx, add_zero]
  zero_mem' _ _ _ _ _ := rfl
  smul_mem' r z hz a b h x hx := by
    change r • (z.v a b h).hom x = 0
    rw [hz a b h x hx, smul_zero]

/-- The dual filtration of `A* = Hom(A, R)`: `F^pA* = Hom(A/F_{p-1}A, R)`, the cochains whose
components vanish on `F_{p-1}A`. It is decreasing and closed under `δ`.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.3.
See more: May, A primer on spectral sequences, §3, last paragraph; Miller, Lectures on Algebraic
Topology.
Catalogue: ht-con-dual-spectral-sequence. -/
def dual : A.dual.DecreasingFiltration where
  piece p n := F.dualPiece p (-(-n))
  anti p q hpq n z hz a b h x hx := hz a b h x (F.mono (by omega : p - 1 ≤ q - 1) _ hx)
  map_d p i j z hz := by
    obtain ⟨z, rfl⟩ : ∃ z' : Cochain _ _ (-(-i)), z' = z := ⟨z, rfl⟩
    intro a b h x hx
    change ((δ (-(-i)) (-(-j)) z).v a b h).hom x = 0
    by_cases hij : -(-i) + 1 = -(-j)
    · rw [δ_v (-(-i)) (-(-j)) hij z a b h (b - 1) (a + 1) (by omega) rfl]
      have h₂ := hz (a + 1) b (by omega) _ (F.map_d (p - 1) (-a) (-(a + 1)) x hx)
      simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
        LinearMap.comp_apply, hz a (b - 1) (by omega) x hx, map_zero, zero_add, Units.smul_def,
        ModuleCat.hom_zsmul, LinearMap.smul_apply]
      erw [h₂]
      exact smul_zero _
    · rw [δ_shape _ _ hij]
      rfl

end ChainComplex.Filtration
