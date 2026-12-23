/-
Tests for Godement's resolution and the complex of derived global sections.
-/
import Canon.Lemmas.DeligneWeight.Godement.Comparison
import Canon.Lemmas.DeligneWeight.Godement.Composition
import Canon.Lemmas.DeligneWeight.Godement.PullBack
import Canon.Lemmas.DeligneWeight.Godement.SheafCohomology
import Canon.Lemmas.DeligneWeight.Godement.Truncation
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CochainSheaf.LocallyContractible
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.One
import Canon.FurtherNotions.DeligneWeight.Godement
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.HomEquiv
import Mathlib.Topology.Sheaves.Flasque

/-!
# Tests for Godement's resolution

* The resolution is exact (`exact_godementCoboundary`), and its sections give back those of a sheaf
  (`existsUnique_godementCoboundary_eq`).
* Each flabby resolution of a presheaf gives the same cohomology
  (`nonempty_sheafCohomology_equiv`).  For a sheaf it is Mathlib's `CategoryTheory.Sheaf.H`
  (`nonempty_sheafCohomology_addEquiv_H`).
* The cohomology of the constant presheaf is the singular cohomology
  (`nonempty_sheafCohomology_constant_equiv`), and the circle has `H¹ = ℚ`
  (`nonempty_sheafCohomology_circle_equiv`).
* The cohomology of `RΓ(X, A)` is that of the global sections if the terms of `A` are flabby sheaves
  (`nonempty_hypercohomology_equiv`), and that of `F` if `A` is a resolution of `F`
  (`nonempty_hypercohomology_equiv_of_resolution`).  In general it is another one
  (`nonempty_hypercohomology_circle_equiv`, `subsingleton_cohomology_circle`).
* A quasi-isomorphism gives an isomorphism of the cohomology
  (`nonempty_hypercohomology_equiv_of_isStalkQuasiIso`), so that of `RΓ(X, A)` is the cohomology of
  the global sections of any flabby resolution of `A`
  (`nonempty_hypercohomology_equiv_of_isFlabby`).
* The canonical truncation `τ≤m K` is Mathlib's (`exists_iso_truncLE`), with its universal property
  (`existsUnique_comp_truncationInclusion`).  That of Godement's resolution of a sheaf gives back
  the sheaf (`exists_iso_truncation_godement`).
* The complex `RΓ(X, τ≤m A)` is a subcomplex of `RΓ(X, A)` with the cohomology of `A` up to the
  degree `m` and none above it (`injective_map_truncationInclusion`, `coboundary_mem_truncation`,
  `mem_truncation_of_coboundary_mem`, `exists_sub_coboundary_mem_truncation`,
  `exists_coboundary_eq_of_mem_truncation`, `exists_sub_coboundary_notMem_truncation`).
-/

noncomputable section

universe w

namespace GodementSanity

open AlgebraicTopology ComparisonTheorems.DeligneWeight CategoryTheory FarTopology.CochainSheaf Opposite
  TopCat.Presheaf TopologicalSpace
open scoped AlgebraicGeometry

variable {X Y Z : TopCat.{0}} {F F' : RationalPresheaf X}

/-! ### The resolution -/

/-- A **flabby sheaf**: each section over an open set extends to the whole space. -/
structure IsFlabby (F : RationalPresheaf X) : Prop where
  isSheaf : TopCat.Presheaf.IsSheaf F
  isFlasque : F.IsFlasque

/-- **The resolution is a complex.** -/
theorem godementCoboundary_godementCoboundary (F : RationalPresheaf X) (n : ℕ) (U : Opens X)
    (s : (godement F n).obj (op U)) :
    (godementCoboundary F (n + 1)).app (op U) ((godementCoboundary F n).app (op U) s) = 0 :=
  congrArg (fun φ => φ.app (op U) s) (godementCoboundary_comp F n)

/-- **The resolution is exact**: on the stalks the kernel of each coboundary is the image of the
one before it. -/
theorem exact_godementCoboundary (F : RationalPresheaf X) (n : ℕ) (x : X) :
    Function.Exact ((stalkFunctor (ModuleCat ℚ) x).map (godementCoboundary F n))
      ((stalkFunctor (ModuleCat ℚ) x).map (godementCoboundary F (n + 1))) :=
  isStalkExact_godementCoboundary F n x

/-- The sections of a sheaf are determined by their germs. -/
theorem injective_germs (hF : TopCat.Presheaf.IsSheaf F) (U : Opens X) :
    Function.Injective ((godementCoboundary F 0).app (op U)) := fun s t h =>
  section_ext ⟨F, hF⟩ U s t fun x hx => congrFun h ⟨x, hx⟩

/-- **The sections of a sheaf** are the sections of the first term of the resolution that go to
zero. -/
theorem existsUnique_godementCoboundary_eq (hF : TopCat.Presheaf.IsSheaf F) {U : Opens X}
    {t : (godement F 1).obj (op U)} (ht : (godementCoboundary F 1).app (op U) t = 0) :
    ∃! s, (godementCoboundary F 0).app (op U) s = t := by
  choose V hV hxV s hs using fun x : U =>
    (isStalkExact_godementCoboundary F 0).exists_restrict_eq ht x.2
  have hg {W : Opens X} (x : U) (h : W ≤ V x) : (godementCoboundary F 0).app (op W)
      (F.map (homOfLE h).op (s x)) = (godement F 1).map (homOfLE (h.trans (hV x))).op t :=
    (NatTrans.naturality_apply (godementCoboundary F 0) (homOfLE h).op (s x)).trans
      (congrArg ((godement F 1).map (homOfLE h).op) (hs x))
  obtain ⟨a, ha, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨F, hF⟩ V U (fun x => homOfLE (hV x))
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩) s fun x y =>
      injective_germs hF _ ((hg x inf_le_left).trans (hg y inf_le_right).symm)
  have hat : (godementCoboundary F 0).app (op U) a = t := funext fun x => congrFun
    ((NatTrans.naturality_apply (godementCoboundary F 0) (homOfLE (hV x)).op a).symm.trans
      ((congrArg _ (ha x)).trans (hs x))) ⟨x.1, hxV x⟩
  exact ⟨a, hat, fun b hb => injective_germs hF U (hb.trans hat.symm)⟩

/-- The resolution of a flabby sheaf is exact on sections. -/
theorem IsFlabby.hasPrimitives (hF : IsFlabby F) (n : ℕ) : HasPrimitives F n := by
  refine HasPrimitives.of_zero (fun W t ht => ?_) n
  obtain ⟨s, hs, -⟩ := existsUnique_godementCoboundary_eq hF.isSheaf ht
  obtain ⟨r, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (hF.isFlasque.epi (homOfLE (le_top : W ≤ ⊤)).op) s
  exact ⟨r, hs⟩

/-- **The pull-back** of sections commutes with the coboundaries. -/
theorem godementPullback_godementCoboundary (f : X ⟶ Y) (F : RationalPresheaf X) (n : ℕ)
    (V : Opens Y) (s : (godement (f _* F) n).obj (op V)) :
    (godementPullback f F (n + 1)).app (op V) ((godementCoboundary (f _* F) n).app (op V) s) =
      (godementCoboundary F n).app (op ((Opens.map f).obj V))
        ((godementPullback f F n).app (op V) s) :=
  congrArg (fun φ => φ.app (op V) s) (godementCoboundary_comp_godementPullback f F n)

/-- **The pull-back along the identity** is the identity. -/
theorem godementPullback_id (F : RationalPresheaf X) (n : ℕ) (U : Opens X)
    (s : (godement F n).obj (op U)) : (godementPullback (𝟙 X) F n).app (op U) s = s := by
  induction n generalizing U with
  | zero => rfl
  | succ n ih =>
    funext x
    obtain ⟨W, hW, t, ht⟩ := exists_germ_eq (godement F n) ((s : ∀ x : U, _) x)
    exact (godementPullback_succ_apply (𝟙 X) F n s x hW t ht.symm).trans
      ((congrArg _ (ih W t)).trans ht)

/-! ### Cohomology -/

/-- The coboundaries of the degree `n` of a sequence of vector spaces. -/
def coboundaries {K : ℕ → Type} [∀ n, AddCommGroup (K n)] [∀ n, Module ℚ (K n)]
    (δ : ∀ n, K n →ₗ[ℚ] K (n + 1)) : ∀ n, Submodule ℚ (K n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (δ n)

/-- The cohomology of the degree `n` of a sequence of vector spaces. -/
abbrev Cohomology {K : ℕ → Type} [∀ n, AddCommGroup (K n)] [∀ n, Module ℚ (K n)]
    (δ : ∀ n, K n →ₗ[ℚ] K (n + 1)) (n : ℕ) : Type :=
  LinearMap.ker (δ n) ⧸ (coboundaries δ n).submoduleOf (LinearMap.ker (δ n))

/-- The cohomology `H^n(X, F)`, by Godement's resolution. -/
abbrev SheafCohomology (F : RationalPresheaf X) : ℕ → Type :=
  Cohomology fun n => ((godementCoboundary F (n + 1)).app (op ⊤)).hom

variable {A : ℕ → RationalPresheaf X} {d : ∀ q, A q ⟶ A (q + 1)}

/-- The cochains of the degree `n` of the complex `RΓ(X, A)`. -/
def ofDegree (A : ℕ → RationalPresheaf X) (n : ℤ) : Submodule ℚ (DerivedSections A) where
  carrier := {u | ∀ b q : ℕ, (b : ℤ) + q ≠ n → u b q = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hu hv b q h := by simp [hu b q h, hv b q h]
  smul_mem' a u hu b q h := by simp [hu b q h]

/-- The cocycles of the degree `n` of the complex `RΓ(X, A)`. -/
abbrev derivedCocycles (d : ∀ q, A q ⟶ A (q + 1)) (n : ℕ) : Submodule ℚ (DerivedSections A) :=
  LinearMap.ker (DerivedSections.coboundary d) ⊓ ofDegree A n

/-- The cohomology `H^n(X, A)` of the complex `RΓ(X, A)`. -/
abbrev Hypercohomology (d : ∀ q, A q ⟶ A (q + 1)) (n : ℕ) : Type :=
  derivedCocycles d n ⧸
    ((ofDegree A (n - 1)).map (DerivedSections.coboundary d)).submoduleOf (derivedCocycles d n)

/-- Two coboundaries of the complex `RΓ(X, A)` in a row are zero. -/
theorem coboundary_coboundary (hd : ∀ q, d q ≫ d (q + 1) = 0) (v : DerivedSections A) :
    DerivedSections.coboundary d (DerivedSections.coboundary d v) = 0 := by
  rw [← sectionsD_top, ← sectionsD_top]
  exact totalD_totalD rowD_rowD (columnD_columnD hd) rowD_columnD v

/-- A linear map that is bijective on the quotients of subspaces. -/
theorem nonempty_quotient_equiv {K L : Type*} [AddCommGroup K] [Module ℚ K] [AddCommGroup L]
    [Module ℚ L] {Z B : Submodule ℚ K} {Z' B' : Submodule ℚ L} (f : K →ₗ[ℚ] L)
    (hf : ∀ z ∈ Z, f z ∈ Z') (hB : ∀ z ∈ Z, f z ∈ B' ↔ z ∈ B)
    (h : ∀ z' ∈ Z', ∃ z ∈ Z, z' - f z ∈ B') :
    Nonempty ((Z ⧸ B.submoduleOf Z) ≃ₗ[ℚ] Z' ⧸ B'.submoduleOf Z') := by
  let g : (Z ⧸ B.submoduleOf Z) →ₗ[ℚ] Z' ⧸ B'.submoduleOf Z' :=
    Submodule.mapQ _ _ (f.restrict hf) fun z hz => (hB z z.2).2 hz
  refine ⟨LinearEquiv.ofBijective g ⟨(injective_iff_map_eq_zero g).2 fun q hq => ?_, fun q => ?_⟩⟩
  · obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
    exact (Submodule.Quotient.mk_eq_zero _).2
      ((hB z z.2).1 ((Submodule.Quotient.mk_eq_zero (B'.submoduleOf Z')).1 hq))
  · obtain ⟨z', rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨z, hz, hz'⟩ := h z' z'.2
    exact ⟨Submodule.Quotient.mk ⟨z, hz⟩, ((Submodule.Quotient.eq (B'.submoduleOf Z')).2 hz').symm⟩

/-- The differential of a family with one element that `v` kills. -/
theorem totalD_single' {K : ℕ → ℕ → Type} [∀ i j, AddCommGroup (K i j)]
    {h : ∀ i j, K i j →+ K (i + 1) j} {v : ∀ i j, K i j →+ K i (j + 1)} {i j : ℕ} {z : K i j}
    (hz : v i j z = 0) :
    totalD h v (Pi.single i (Pi.single j z)) = Pi.single (i + 1) (Pi.single j (h i j z)) := by
  funext i' j'
  refine (totalD_swap _ i' j').symm.trans ?_
  rw [show (fun j' i' => (Pi.single i (Pi.single j z) : ∀ i j, K i j) i' j') =
    Pi.single j (Pi.single i z) from funext fun j' => funext fun i' => single_single_swap z i' j',
    totalD_single (K := fun j i => K i j) hz]
  exact (single_single_swap (K := K) (h i j z) i' j').symm

/-- **The cohomology of a complex of flabby sheaves** is that of its global sections. -/
theorem nonempty_hypercohomology_equiv (hA : ∀ q, IsFlabby (A q)) (hd : ∀ q, d q ≫ d (q + 1) = 0)
    (n : ℕ) :
    Nonempty (Cohomology (fun q => ((d q).app (op ⊤)).hom) n ≃ₗ[ℚ] Hypercohomology d n) := by
  let g (n : ℕ) : (A n).obj (op ⊤) →ₗ[ℚ] (godement (A n) 1).obj (op ⊤) :=
    ((godementCoboundary (A n) 0).app (op ⊤)).hom
  let Q (n : ℕ) : (A n).obj (op ⊤) →ₗ[ℚ] DerivedSections A :=
    LinearMap.single ℚ _ 0 ∘ₗ LinearMap.single ℚ _ n ∘ₗ g n
  have hg0 {n : ℕ} : Function.Injective (g n) := injective_germs (hA n).isSheaf ⊤
  have hg1 {n : ℕ} {t} (ht : rowD A ⊤ 0 n t = 0) : ∃ a, g n a = t :=
    (existsUnique_godementCoboundary_eq (hA n).isSheaf ((smul_eq_zero_iff_right
      (pow_ne_zero n (neg_ne_zero.2 (one_ne_zero (α := ℚ))))).1 ht)).exists
  have hgd {n : ℕ} (a) : rowD A ⊤ 0 n (g n a) = 0 := (congrArg ((-1 : ℚ) ^ n • ·)
    (congrArg (fun φ => φ.app (op ⊤) a) (godementCoboundary_comp (A n) 0))).trans (smul_zero _)
  have hdg {n : ℕ} (a) : columnD d ⊤ 0 n (g n a) = g (n + 1) ((d n).app (op ⊤) a) :=
    (congrArg (fun φ => φ.app (op ⊤) a) (comp_toDiscontinuous (d n))).symm
  have hQn {n i j : ℕ} (h : i + j ≠ n) (a) : Q n a i j = 0 :=
    single_single_of_add_ne (K := fun b q => (godement (A q) (b + 1)).obj (op ⊤)) (i := 0)
      (by rwa [zero_add]) (g n a)
  have hQ {n : ℕ} (a) : DerivedSections.coboundary d (Q n a) = Q (n + 1) ((d n).app (op ⊤) a) :=
    (sectionsD_top d _).symm.trans ((totalD_single (hgd a)).trans
      (congrArg (Pi.single 0) (congrArg (Pi.single (n + 1)) (hdg a))))
  have hr := exists_rowD_eq (W := ⊤) fun q => (hA q).hasPrimitives 0
  refine nonempty_quotient_equiv (Q n) (fun a ha => ⟨?_, fun b q h => hQn (by omega) a⟩)
    (fun a ha => ⟨?_, fun ha => ?_⟩) fun x hx => ?_
  · exact (hQ a).trans ((congrArg _ ha).trans (map_zero _))
  · rintro ⟨u, hu, h⟩
    cases n with
    | zero =>
      have hu0 : u = 0 := funext fun b => funext fun q => hu b q (by omega)
      exact hg0 (Pi.single_injective 0 (Pi.single_injective 0
        (h.symm.trans ((congrArg _ hu0).trans ((map_zero _).trans (map_zero (Q 0)).symm)))))
    | succ n =>
      obtain ⟨y, hy, hy'⟩ := exists_eq_of_single_eq_totalD rowD_rowD (columnD_columnD hd)
        rowD_columnD hr (u := u) (fun i j hij => hu i j (by omega)) (z := g (n + 1) a)
        (h.symm.trans (sectionsD_top d u).symm)
      obtain ⟨a', rfl⟩ := hg1 hy
      exact ⟨a', hg0 ((hdg a').symm.trans hy')⟩
  · cases n with
    | zero => exact ⟨0, zero_mem _, (map_zero _).trans
        ((congrArg (Q 0) ((Submodule.mem_bot ℚ).1 ha)).trans (map_zero _)).symm⟩
    | succ n =>
      obtain ⟨a', rfl⟩ := ha
      exact ⟨Q n a', fun b q h => hQn (by omega) a', hQ a'⟩
  · obtain ⟨z, u, hz, hz', hu, h⟩ := exists_eq_single_add_totalD rowD_rowD (columnD_columnD hd)
      rowD_columnD hr (n := n) (fun i j hij => hx.2 i j (by omega)) ((sectionsD_top d x).trans hx.1)
    obtain ⟨a, rfl⟩ := hg1 hz
    exact ⟨a, hg0 ((hdg a).symm.trans (hz'.trans (map_zero _).symm)), u,
      fun b q h => hu b q (by omega), (sectionsD_top d u).symm.trans (eq_sub_of_add_eq' h.symm)⟩

/-- **The cohomology of a resolution**: if the complex `A` is a resolution of the presheaf `F`, then
its cohomology is that of `F`. -/
theorem nonempty_hypercohomology_equiv_of_resolution (hd : ∀ q, d q ≫ d (q + 1) = 0) {ε : F ⟶ A 0}
    (hεd : ε ≫ d 0 = 0) (hε : ∀ x, Function.Injective ((stalkFunctor (ModuleCat ℚ) x).map ε))
    (hεx : IsStalkExact ε (d 0)) (hdx : ∀ q, IsStalkExact (d q) (d (q + 1))) (n : ℕ) :
    Nonempty (SheafCohomology F n ≃ₗ[ℚ] Hypercohomology d n) := by
  let e (n : ℕ) : (godement F (n + 1)).obj (op ⊤) →ₗ[ℚ] (godement (A 0) (n + 1)).obj (op ⊤) :=
    ((godementMap ε (n + 1)).app (op ⊤)).hom
  let P (n : ℕ) : (godement F (n + 1)).obj (op ⊤) →ₗ[ℚ] DerivedSections A :=
    LinearMap.single ℚ _ n ∘ₗ LinearMap.single ℚ _ 0 ∘ₗ e n
  have he0 {n : ℕ} {s} (hs : e n s = 0) : s = 0 := by
    have h0 : IsStalkExact (0 : F ⟶ F) ε := isStalkExact_of_comp_eq_zero Limits.zero_comp
      fun x s hs => ⟨0, (map_zero _).trans (hε x (hs.trans (map_zero _).symm)).symm⟩
    obtain ⟨r, rfl⟩ := (h0.godementMap n).exists_discontinuousMap_eq hs
    exact congrArg (fun φ : _ ⟶ godement F (n + 1) => φ.app (op ⊤) r) (godementMap_zero (n + 1))
  have he1 {n : ℕ} {t} (ht : columnD d ⊤ n 0 t = 0) : ∃ s, e n s = t :=
    (hεx.godementMap n).exists_discontinuousMap_eq ht
  have hed {n : ℕ} (s) : columnD d ⊤ n 0 (e n s) = 0 :=
    (congrArg (fun φ => φ.app (op ⊤) s) (godementMap_comp ε (d 0) (n + 1)).symm).trans
      ((congrArg (fun φ => (godementMap φ (n + 1)).app (op ⊤) s) hεd).trans (congrArg
        (fun φ : _ ⟶ godement (A 1) (n + 1) => φ.app (op ⊤) s) (godementMap_zero (n + 1))))
  have hde {n : ℕ} (s) : rowD A ⊤ n 0 (e n s) =
      e (n + 1) ((godementCoboundary F (n + 1)).app (op ⊤) s) :=
    (one_smul ℚ _).trans
      (congrArg (fun φ => φ.app (op ⊤) s) (godementMap_comp_godementCoboundary ε (n + 1)))
  have hPn {n i j : ℕ} (h : i + j ≠ n) (s) : P n s i j = 0 :=
    single_single_of_add_ne (K := fun b q => (godement (A q) (b + 1)).obj (op ⊤)) h (e n s)
  have hP {n : ℕ} (s) : DerivedSections.coboundary d (P n s) =
      P (n + 1) ((godementCoboundary F (n + 1)).app (op ⊤) s) :=
    (sectionsD_top d _).symm.trans ((totalD_single' (hed s)).trans
      (congrArg (Pi.single (n + 1)) (congrArg (Pi.single 0) (hde s))))
  have hc := fun b q => exists_columnD_eq (W := ⊤) (hdx q) b
  refine nonempty_quotient_equiv (P n) (fun s hs => ⟨?_, fun b q h => hPn (by omega) s⟩)
    (fun s hs => ⟨?_, fun hs => ?_⟩) fun x hx => ?_
  · exact (hP s).trans ((congrArg _ hs).trans (map_zero _))
  · rintro ⟨u, hu, h⟩
    cases n with
    | zero =>
      have hu0 : u = 0 := funext fun b => funext fun q => hu b q (by omega)
      exact he0 ((Pi.single_injective 0 (Pi.single_injective 0 (h.symm.trans
        ((congrArg _ hu0).trans ((map_zero _).trans (map_zero (P 0)).symm))))).trans (map_zero _))
    | succ n =>
      obtain ⟨y, hy, hy'⟩ := exists_eq_of_single_eq_totalD' rowD_rowD (columnD_columnD hd)
        rowD_columnD hc (u := u) (fun i j hij => hu i j (by omega)) (z := e (n + 1) s)
        (h.symm.trans (sectionsD_top d u).symm)
      obtain ⟨r, rfl⟩ := he1 hy
      refine ⟨r, sub_eq_zero.1 (he0 ((map_sub _ _ _).trans (sub_eq_zero.2 ?_)))⟩
      exact (hde r).symm.trans hy'
  · cases n with
    | zero => exact ⟨0, zero_mem _, (map_zero _).trans
        ((congrArg (P 0) ((Submodule.mem_bot ℚ).1 hs)).trans (map_zero _)).symm⟩
    | succ n =>
      obtain ⟨r, rfl⟩ := hs
      exact ⟨P n r, fun b q h => hPn (by omega) r, hP r⟩
  · obtain ⟨z, u, hz, hz', hu, h⟩ := exists_eq_single_add_totalD' rowD_rowD (columnD_columnD hd)
      rowD_columnD hc (n := n) (fun i j hij => hx.2 i j (by omega))
        ((sectionsD_top d x).trans hx.1)
    obtain ⟨s, rfl⟩ := he1 hz
    exact ⟨s, he0 ((hde s).symm.trans hz'), u, fun b q h => hu b q (by omega),
      (sectionsD_top d u).symm.trans (eq_sub_of_add_eq' h.symm)⟩

/-- **Any flabby resolution** gives the cohomology of a presheaf. -/
theorem nonempty_sheafCohomology_equiv (hA : ∀ q, IsFlabby (A q)) (hd : ∀ q, d q ≫ d (q + 1) = 0)
    {ε : F ⟶ A 0} (hεd : ε ≫ d 0 = 0)
    (hε : ∀ x, Function.Injective ((stalkFunctor (ModuleCat ℚ) x).map ε))
    (hεx : IsStalkExact ε (d 0)) (hdx : ∀ q, IsStalkExact (d q) (d (q + 1))) (n : ℕ) :
    Nonempty (SheafCohomology F n ≃ₗ[ℚ] Cohomology (fun q => ((d q).app (op ⊤)).hom) n) :=
  have ⟨f⟩ := nonempty_hypercohomology_equiv_of_resolution hd hεd hε hεx hdx n
  have ⟨g⟩ := nonempty_hypercohomology_equiv hA hd n
  ⟨f ≪≫ₗ g.symm⟩

/-- **The cohomology of a sheaf** is Mathlib's. -/
theorem nonempty_sheafCohomology_addEquiv_H [HasExt.{w} (GroupSheaf X)] (F : RationalSheaf X)
    (n : ℕ) : Nonempty (SheafCohomology F.obj n ≃+ Sheaf.H (toGroupSheaf.obj F) n) := by
  obtain ⟨φ, hφ, h⟩ : ∃ φ : LinearMap.ker ((godementCoboundary F.obj (n + 1)).app (op ⊤)).hom →+
      Sheaf.H (toGroupSheaf.obj F) n, Function.Surjective φ ∧ ∀ z, φ z = 0 ↔ z.1 ∈
        coboundaries (fun n => ((godementCoboundary F.obj (n + 1)).app (op ⊤)).hom) n := by
    cases n with
    | zero =>
      obtain ⟨e⟩ := nonempty_ker_godement_addEquiv_H F
      exact ⟨e, e.surjective, fun z => e.map_eq_zero_iff.trans Subtype.ext_iff⟩
    | succ n => exact exists_ker_godement_addMonoidHom_H F n
  exact ⟨AddEquiv.ofBijective (QuotientAddGroup.lift (Submodule.toAddSubgroup _) φ fun z hz =>
    (h z).2 hz) ⟨(injective_iff_map_eq_zero _).2 fun q hq => by
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
      exact (QuotientAddGroup.eq_zero_iff z).2 ((h z).1 hq), fun c =>
        have ⟨z, hz⟩ := hφ c
        ⟨QuotientAddGroup.mk z, hz⟩⟩⟩

/-- **The cohomology of the constant sheaf** on a locally contractible metrizable space is the
singular cohomology. -/
theorem nonempty_sheafCohomology_constant_equiv (M : Type) [TopologicalSpace M] [MetrizableSpace M]
    (hM : LocallyContractibleSpace M) (n : ℕ) :
    Nonempty (SheafCohomology (constantPresheaf (TopCat.of M)) n ≃ₗ[ℚ]
      singularCohomologyB ℚ M ℚ n) := by
  let X := TopCat.of M
  have hp := paracompactSpace_opens (X := M)
  obtain ⟨f⟩ := nonempty_hypercohomology_equiv_of_resolution (cochainPresheafD_comp X)
    constantPresheafHom_comp (fun x => (injective_iff_map_eq_zero _).2 fun s hs => by
      obtain ⟨r, hr⟩ := (isStalkExact_zero_constantPresheafHom X x s).1 hs
      obtain ⟨U, hU, r, rfl⟩ := exists_germ_eq (constantPresheaf X) r
      rw [← hr, stalkMap_germ]
      exact map_zero ((constantPresheaf X).germ U x hU).hom)
    (isStalkExact_constantPresheafHom hM) (isStalkExact_cochainPresheafD hM) n
  let P (n : ℕ) : singularCochain (⊤ : Opens X) ℚ n →ₗ[ℚ] DerivedSections (cochainPresheaf ℚ X) :=
    LinearMap.single ℚ _ 0 ∘ₗ LinearMap.single ℚ _ n ∘ₗ cochainGerms ⊤
  have hPn {n i j : ℕ} (h : i + j ≠ n) (a) : P n a i j = 0 :=
    single_single_of_add_ne (K := fun b q => (godement (cochainPresheaf ℚ X q) (b + 1)).obj (op ⊤))
      (i := 0) (by rwa [zero_add]) (cochainGerms ⊤ a)
  have hP {n : ℕ} (a) : DerivedSections.coboundary (cochainPresheafD ℚ X) (P n a) =
      P (n + 1) (singularCoboundary ℚ (⊤ : Opens X) ℚ n a) :=
    (sectionsD_top _ _).symm.trans ((totalD_single ((congrArg ((-1 : ℚ) ^ n • ·) (congrArg
      (fun φ => φ.app (op ⊤) a) (godementCoboundary_comp (cochainPresheaf ℚ X n) 0))).trans
        (smul_zero _))).trans (congrArg (Pi.single 0) (congrArg (Pi.single (n + 1))
          (cochainGerms_singularCoboundary a).symm)))
  obtain ⟨g⟩ : Nonempty (singularCohomologyB ℚ (⊤ : Opens X) ℚ n ≃ₗ[ℚ]
      Hypercohomology (cochainPresheafD ℚ X) n) := by
    refine nonempty_quotient_equiv (P n) (fun a ha => ⟨?_, fun b q h => hPn (by omega) a⟩)
      (fun a ha => ⟨?_, fun hs => ?_⟩) fun x hx => ?_
    · exact (hP a).trans ((congrArg _ ha).trans (map_zero _))
    · rintro ⟨u, hu, h⟩
      exact mem_singularCoboundaries_of_sectionsD hp ha (u := u) (fun b q h => hu b q (by omega))
        (h.symm.trans (sectionsD_top _ u).symm)
    · cases n with
      | zero => exact ⟨0, zero_mem _, (map_zero _).trans
          ((congrArg (P 0) (mem_singularCoboundaries_zero_iff.1 hs)).trans (map_zero _)).symm⟩
      | succ n =>
        obtain ⟨r, rfl⟩ := mem_singularCoboundaries_succ_iff.1 hs
        exact ⟨P n r, fun b q h => hPn (by omega) r, hP r⟩
    · obtain ⟨a, u, ha, hu, h⟩ := exists_eq_germs_add_sectionsD hp (n := n)
        (fun i j hij => hx.2 i j (by omega)) ((sectionsD_top _ x).trans hx.1)
      exact ⟨a, ha, u, fun b q h => hu b q (by omega),
        (sectionsD_top _ u).symm.trans (eq_sub_of_add_eq' h.symm)⟩
  exact ⟨f ≪≫ₗ g.symm ≪≫ₗ (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ n
    (Homeomorph.Set.univ M).toHomotopyEquiv).symm⟩

/-- The circle is locally contractible. -/
theorem locallyContractibleSpace_circle : LocallyContractibleSpace Circle := by
  have : StronglyLocallyContractibleSpace Circle := ⟨fun x => Filter.hasBasis_self.2 fun t ht => by
    obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.1 ht
    obtain ⟨W, hW, hxW, h⟩ := exists_contractible_opens_le (exists_chart_of_isLocalHomeomorph
      isLocalHomeomorph_circleExp Circle.exp_surjective fun _ => ⟨.refl ℝ, trivial⟩) x ⟨U, ho⟩ hx
    exact ⟨W, W.isOpen.mem_nhds hxW, h, fun _ hy => hU (hW hy)⟩⟩
  exact StronglyLocallyContractibleSpace.locallyContractible

/-- **The circle** has the cohomology `H¹(S¹, ℚ) = ℚ`. -/
theorem nonempty_sheafCohomology_circle_equiv :
    Nonempty (SheafCohomology (constantPresheaf (TopCat.of Circle)) 1 ≃ₗ[ℚ] ℚ) :=
  have ⟨e⟩ := nonempty_sheafCohomology_constant_equiv Circle locallyContractibleSpace_circle 1
  ⟨e ≪≫ₗ singularCohomologyOneCircle ℚ ℚ⟩

/-- The terms of the complex with the presheaf `F` in the degree `0` and zero in the others. -/
def single (F : RationalPresheaf X) : ℕ → RationalPresheaf X
  | 0 => F
  | _ + 1 => (Functor.const _).obj (ModuleCat.of ℚ PUnit)

/-- The maps of this complex. -/
def singleMap (F : RationalPresheaf X) (q : ℕ) : single F q ⟶ single F (q + 1) := 0

/-- **The cohomology of a presheaf** is that of the complex with this presheaf in the degree `0`. -/
theorem nonempty_hypercohomology_single_equiv (F : RationalPresheaf X) (n : ℕ) :
    Nonempty (SheafCohomology F n ≃ₗ[ℚ] Hypercohomology (singleMap F) n) := by
  have hid (x : X) (s : F.stalk x) : stalkMap (𝟙 F) x s = s :=
    ConcreteCategory.congr_hom ((stalkFunctor (ModuleCat ℚ) x).map_id F) s
  have h0 (q : ℕ) (x : X) (s : (single F (q + 1)).stalk x) : s = 0 := by
    obtain ⟨U, hU, s, rfl⟩ := exists_germ_eq (single F (q + 1)) s
    exact map_zero ((single F (q + 1)).germ U x hU).hom
  exact nonempty_hypercohomology_equiv_of_resolution (F := F) (fun _ => Limits.comp_zero)
    (ε := 𝟙 F) Limits.comp_zero (fun x s t h => (hid x s).symm.trans (h.trans (hid x t)))
    (isStalkExact_of_comp_eq_zero Limits.comp_zero fun x s _ => ⟨s, hid x s⟩)
    (fun q => isStalkExact_of_comp_eq_zero Limits.comp_zero fun x s _ =>
      ⟨0, (map_zero _).trans (h0 q x s).symm⟩) n

/-- **The complex `RΓ(S¹, ℚ)`** has the cohomology `ℚ` in the degree `1`. -/
theorem nonempty_hypercohomology_circle_equiv :
    Nonempty (Hypercohomology (singleMap (constantPresheaf (TopCat.of Circle))) 1 ≃ₗ[ℚ] ℚ) :=
  have ⟨e⟩ := nonempty_hypercohomology_single_equiv (constantPresheaf (TopCat.of Circle)) 1
  have ⟨f⟩ := nonempty_sheafCohomology_circle_equiv
  ⟨e.symm ≪≫ₗ f⟩

/-- **The global sections of a complex that is not flabby** can have another cohomology: those of
the constants on the circle have none in the degree `1`. -/
theorem subsingleton_cohomology_circle : Subsingleton (Cohomology (fun q =>
    ((singleMap (constantPresheaf (TopCat.of Circle)) q).app (op ⊤)).hom) 1) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
  exact congrArg _ (Subtype.ext (Subsingleton.elim (α := PUnit) _ _))

/-! ### Quasi-isomorphisms -/

variable {B : ℕ → RationalPresheaf X} {e : ∀ q, B q ⟶ B (q + 1)}

/-- The maps `f` of two complexes of vector spaces are bijective on the cohomology. -/
def IsQuasiIso {K L : ℕ → Type} [∀ n, AddCommGroup (K n)] [∀ n, Module ℚ (K n)]
    [∀ n, AddCommGroup (L n)] [∀ n, Module ℚ (L n)] (δ : ∀ n, K n →ₗ[ℚ] K (n + 1))
    (ε : ∀ n, L n →ₗ[ℚ] L (n + 1)) (f : ∀ n, K n →ₗ[ℚ] L n) : Prop :=
  (∀ n s, δ n s = 0 → f n s ∈ coboundaries ε n → s ∈ coboundaries δ n) ∧
    ∀ n t, ε n t = 0 → ∃ s, δ n s = 0 ∧ t - f n s ∈ coboundaries ε n

/-- The maps `φ` of two complexes of presheaves are bijective on the cohomology of the stalks. -/
abbrev IsStalkQuasiIso (d : ∀ q, A q ⟶ A (q + 1)) (e : ∀ q, B q ⟶ B (q + 1)) (φ : ∀ q, A q ⟶ B q) :
    Prop :=
  ∀ x, IsQuasiIso (fun q => stalkMap (d q) x) (fun q => stalkMap (e q) x) fun q => stalkMap (φ q) x

/-- The discontinuous sections take quasi-isomorphisms to quasi-isomorphisms on sections. -/
theorem isQuasiIso_discontinuous {φ : ∀ q, A q ⟶ B q} (h : IsStalkQuasiIso d e φ) (U : Opens X) :
    IsQuasiIso (fun q => ((discontinuousMap (d q)).app (op U)).hom)
      (fun q => ((discontinuousMap (e q)).app (op U)).hom)
      fun q => ((discontinuousMap (φ q)).app (op U)).hom := by
  have hB {A : ℕ → RationalPresheaf X} {d : ∀ q, A q ⟶ A (q + 1)} (q : ℕ)
      (s : (discontinuous (A q)).obj (op U)) :
      s ∈ coboundaries (fun q => ((discontinuousMap (d q)).app (op U)).hom) q ↔
        ∀ x : U, s x ∈ coboundaries (fun q => stalkMap (d q) x.1) q := by
    cases q with
    | zero => exact funext_iff
    | succ q =>
      refine ⟨?_, fun hs => ?_⟩
      · rintro ⟨r, rfl⟩ x
        exact ⟨r x, rfl⟩
      · choose r hr using hs
        exact ⟨r, funext hr⟩
  refine ⟨fun n s hs hf => (hB n s).2 fun x => (h x.1).1 n (s x) (congrFun hs x) ((hB n _).1 hf x),
    fun n t ht => ?_⟩
  choose s hs hst using fun x : U => (h x.1).2 n (t x) (congrFun ht x)
  exact ⟨s, funext hs, (hB n _).2 hst⟩

/-- The germ of a coboundary is a coboundary. -/
theorem germ_mem_coboundaries {U : Opens X} {x : X} (hx : x ∈ U) {n : ℕ} {s : (A n).obj (op U)}
    (hs : s ∈ coboundaries (fun q => ((d q).app (op U)).hom) n) :
    (A n).germ U x hx s ∈ coboundaries (fun q => stalkMap (d q) x) n := by
  cases n with
  | zero =>
    rw [(Submodule.mem_bot ℚ).1 hs]
    exact (Submodule.mem_bot ℚ).2 (map_zero ((A 0).germ U x hx).hom)
  | succ n =>
    obtain ⟨r, rfl⟩ := hs
    exact ⟨(A n).germ U x hx r, stalkMap_germ (d n) hx r⟩

/-- A section whose germ is a coboundary is a coboundary near the point. -/
theorem exists_restrict_mem_coboundaries {U : Opens X} {x : X} (hx : x ∈ U) {n : ℕ}
    {s : (A n).obj (op U)}
    (hs : (A n).germ U x hx s ∈ coboundaries (fun q => stalkMap (d q) x) n) :
    ∃ (V : Opens X) (hV : V ≤ U), x ∈ V ∧
      (A n).map (homOfLE hV).op s ∈ coboundaries (fun q => ((d q).app (op V)).hom) n := by
  cases n with
  | zero => exact exists_restrict_eq_zero hx hs
  | succ n =>
    obtain ⟨r, hr⟩ := hs
    obtain ⟨W, hW, r, rfl⟩ := exists_germ_eq (A n) r
    obtain ⟨V, hV, i, j, he⟩ :=
      germ_eq (A (n + 1)) x hW hx _ _ ((stalkMap_germ (d n) hW r).symm.trans hr)
    exact ⟨V, j.le, hV, (A n).map i.op r, (NatTrans.naturality_apply (d n) i.op r).trans he⟩

/-- Maps that are bijective on the cohomology of the sections over all open sets are so on that of
the stalks. -/
theorem isStalkQuasiIso_of_sections {φ : ∀ q, A q ⟶ B q}
    (h : ∀ U : Opens X, IsQuasiIso (fun q => ((d q).app (op U)).hom)
      (fun q => ((e q).app (op U)).hom) fun q => ((φ q).app (op U)).hom) :
    IsStalkQuasiIso d e φ := by
  -- a section whose coboundary has the germ zero is a cocycle near the point
  have hc {A : ℕ → RationalPresheaf X} {d : ∀ q, A q ⟶ A (q + 1)} {n : ℕ} {x : X}
      {s : (A n).stalk x} (hs : stalkMap (d n) x s = 0) : ∃ (U : Opens X) (hU : x ∈ U)
        (t : (A n).obj (op U)), (d n).app (op U) t = 0 ∧ (A n).germ U x hU t = s := by
    obtain ⟨U, hU, s, rfl⟩ := exists_germ_eq (A n) s
    obtain ⟨V, hVU, hV, he⟩ := exists_restrict_eq_zero hU ((stalkMap_germ (d n) hU s).symm.trans hs)
    exact ⟨V, hV, (A n).map (homOfLE hVU).op s, (NatTrans.naturality_apply (d n) _ s).trans he,
      germ_res_apply (A n) (homOfLE hVU) x hV s⟩
  refine fun x => ⟨fun n s hs hf => ?_, fun n t ht => ?_⟩
  · obtain ⟨U, hU, s, hs', rfl⟩ := hc hs
    obtain ⟨V, hVU, hV, hf'⟩ := exists_restrict_mem_coboundaries hU
      ((stalkMap_germ (φ n) hU s).symm ▸ hf)
    have := germ_mem_coboundaries hV ((h V).1 n ((A n).map (homOfLE hVU).op s)
      ((NatTrans.naturality_apply (d n) _ s).trans ((congrArg _ hs').trans
        (map_zero ((A (n + 1)).map _).hom)))
      ((NatTrans.naturality_apply (φ n) _ s).symm ▸ hf'))
    rwa [germ_res_apply] at this
  · obtain ⟨U, hU, t, ht', rfl⟩ := hc ht
    obtain ⟨s, hs, hst⟩ := (h U).2 n t ht'
    refine ⟨(A n).germ U x hU s, (stalkMap_germ (d n) hU s).trans ((congrArg _ hs).trans
      (map_zero ((A (n + 1)).germ U x hU).hom)), ?_⟩
    have := germ_mem_coboundaries hU hst
    rw [stalkMap_germ]
    exact (map_sub ((B n).germ U x hU).hom _ _) ▸ this

/-- Godement's resolutions keep quasi-isomorphisms. -/
theorem isStalkQuasiIso_godementMap {φ : ∀ q, A q ⟶ B q} (h : IsStalkQuasiIso d e φ) (b : ℕ) :
    IsStalkQuasiIso (A := fun q => godement (A q) b) (B := fun q => godement (B q) b)
      (fun q => godementMap (d q) b) (fun q => godementMap (e q) b)
      fun q => godementMap (φ q) b := by
  induction b with
  | zero => exact h
  | succ b ih => exact isStalkQuasiIso_of_sections (isQuasiIso_discontinuous ih)

section Cone

/-- The terms of the mapping cone of a map from the double complex `K` to the double complex `L`. -/
def Cone (K L : ℕ → ℕ → Type) (i : ℕ) : ℕ → Type
  | 0 => K i 0
  | j + 1 => K i (j + 1) × L i j

variable {K L : ℕ → ℕ → Type} [∀ i j, AddCommGroup (K i j)] [∀ i j, AddCommGroup (L i j)]

instance (i : ℕ) : ∀ j, AddCommGroup (Cone K L i j)
  | 0 => inferInstanceAs (AddCommGroup (K i 0))
  | j + 1 => inferInstanceAs (AddCommGroup (K i (j + 1) × L i j))

variable (h : ∀ i j, K i j →+ K (i + 1) j) (v : ∀ i j, K i j →+ K i (j + 1))
  (h' : ∀ i j, L i j →+ L (i + 1) j) (v' : ∀ i j, L i j →+ L i (j + 1)) (f : ∀ i j, K i j →+ L i j)

/-- The first differential of the mapping cone. -/
def coneRow (i : ℕ) : ∀ j, Cone K L i j →+ Cone K L (i + 1) j
  | 0 => h i 0
  | j + 1 => (h i (j + 1)).prodMap (-h' i j)

/-- The second differential of the mapping cone. -/
def coneColumn (i : ℕ) : ∀ j, Cone K L i j →+ Cone K L i (j + 1)
  | 0 => (v i 0).prod (f i 0)
  | j + 1 => ((v i (j + 1)).comp (AddMonoidHom.fst _ _)).prod
      ((f i (j + 1)).comp (AddMonoidHom.fst _ _) - (v' i j).comp (AddMonoidHom.snd _ _))

/-- The element of the mapping cone with the given parts. -/
def conePair (x : ∀ i j, K i j) (y : ∀ i j, L i j) (i : ℕ) : ∀ j, Cone K L i j
  | 0 => x i 0
  | j + 1 => (x i (j + 1), y i j)

theorem totalD_conePair (x : ∀ i j, K i j) (y : ∀ i j, L i j) :
    totalD (coneRow h h') (coneColumn v v' f) (conePair x y) =
      conePair (totalD h v x) (fun i j => f i j (x i j) - totalD h' v' y i j) := by
  funext i j
  rcases j with _ | j
  · cases i <;> rfl
  · refine Prod.ext (α := K i (j + 1)) (β := L i j) (by cases i <;> cases j <;> rfl) ?_
    rcases i with _ | i <;> rcases j with _ | j
    · change 0 + f 0 0 (x 0 0) = f 0 0 (x 0 0) - (0 + 0)
      abel
    · change 0 + (f 0 (j + 1) (x 0 (j + 1)) - v' 0 j (y 0 j)) =
        f 0 (j + 1) (x 0 (j + 1)) - (0 + v' 0 j (y 0 j))
      abel
    · change -h' i 0 (y i 0) + f (i + 1) 0 (x (i + 1) 0) =
        f (i + 1) 0 (x (i + 1) 0) - (h' i 0 (y i 0) + 0)
      abel
    · change -h' i (j + 1) (y i (j + 1)) +
          (f (i + 1) (j + 1) (x (i + 1) (j + 1)) - v' (i + 1) j (y (i + 1) j)) =
        f (i + 1) (j + 1) (x (i + 1) (j + 1)) -
          (h' i (j + 1) (y i (j + 1)) + v' (i + 1) j (y (i + 1) j))
      abel

omit [∀ i j, AddCommGroup (K i j)] [∀ i j, AddCommGroup (L i j)] in
/-- The parts of an element of the mapping cone. -/
theorem exists_eq_conePair (w : ∀ i j, Cone K L i j) : ∃ x y, conePair x y = w :=
  ⟨fun i j => match j with
    | 0 => w i 0
    | j + 1 => (w i (j + 1)).1, fun i j => (w i (j + 1)).2, funext fun i => funext fun j => by
      cases j <;> rfl⟩

omit [∀ i j, AddCommGroup (K i j)] [∀ i j, AddCommGroup (L i j)] in
/-- An element of the mapping cone is determined by its parts. -/
theorem conePair_eq_iff {x x' : ∀ i j, K i j} {y y' : ∀ i j, L i j} :
    conePair x y = conePair x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h => ⟨funext fun i => funext fun j => ?_, funext fun i => funext fun j => ?_⟩, ?_⟩
  · cases j with
    | zero => exact congrFun (congrFun h i) 0
    | succ j => exact congrArg Prod.fst (congrFun (congrFun h i) (j + 1))
  · exact congrArg Prod.snd (congrFun (congrFun h i) (j + 1))
  · rintro ⟨rfl, rfl⟩
    rfl

variable {h v h' v' f} (hh : ∀ i j x, h (i + 1) j (h i j x) = 0)
  (vv : ∀ i j x, v i (j + 1) (v i j x) = 0)
  (hv : ∀ i j x, h i (j + 1) (v i j x) + v (i + 1) j (h i j x) = 0)
  (hh' : ∀ i j x, h' (i + 1) j (h' i j x) = 0) (vv' : ∀ i j x, v' i (j + 1) (v' i j x) = 0)
  (hv' : ∀ i j x, h' i (j + 1) (v' i j x) + v' (i + 1) j (h' i j x) = 0)
  (fh : ∀ i j x, f (i + 1) j (h i j x) = h' i j (f i j x))
  (fv : ∀ i j x, f i (j + 1) (v i j x) = v' i j (f i j x))
  (h0 : ∀ i x, coneColumn v v' f i 0 x = 0 → x = 0)
  (hex : ∀ i j x, coneColumn v v' f i (j + 1) x = 0 → ∃ y, coneColumn v v' f i j y = x)

include hh vv hv hh' vv' hv' fh fv h0 hex

/-- If the columns of the mapping cone are exact, so is its total complex. -/
theorem exists_totalD_eq_conePair {n : ℕ} {x : ∀ i j, K i j} {y : ∀ i j, L i j}
    (hx : ∀ i j, i + j ≠ n → x i j = 0) (hy : ∀ i j, i + j + 1 ≠ n → y i j = 0)
    (hdx : totalD h v x = 0) (hxy : ∀ i j, f i j (x i j) = totalD h' v' y i j) :
    ∃ (r : ∀ i j, K i j) (u : ∀ i j, L i j), (∀ i j, i + j + 1 ≠ n → r i j = 0) ∧
      (∀ i j, i + j + 2 ≠ n → u i j = 0) ∧ totalD h v r = x ∧
        ∀ i j, f i j (r i j) - totalD h' v' u i j = y i j := by
  have h1 i j w : coneRow h h' (i + 1) j (coneRow h h' i j w) = 0 := by
    cases j with
    | zero => exact hh i 0 w
    | succ j => exact Prod.ext (hh i (j + 1) w.1) (by
        change -h' (i + 1) j (-h' i j w.2) = 0
        rw [map_neg, neg_neg, hh'])
  have h2 i j w : coneColumn v v' f i (j + 1) (coneColumn v v' f i j w) = 0 := by
    cases j with
    | zero => exact Prod.ext (vv i 0 w) (sub_eq_zero.2 (fv i 0 w))
    | succ j => exact Prod.ext (vv i (j + 1) w.1) (by
        change f i (j + 2) (v i (j + 1) w.1) - v' i (j + 1) (f i (j + 1) w.1 - v' i j w.2) = 0
        rw [map_sub, vv', sub_zero, fv, sub_self])
  have h3 i j w : coneRow h h' i (j + 1) (coneColumn v v' f i j w) +
      coneColumn v v' f (i + 1) j (coneRow h h' i j w) = 0 := by
    cases j with
    | zero =>
      exact Prod.ext (hv i 0 w)
        ((congrArg (-h' i 0 (f i 0 w) + ·) (fh i 0 w)).trans (neg_add_cancel _))
    | succ j => exact Prod.ext (hv i (j + 1) w.1) (by
        change -h' i (j + 1) (f i (j + 1) w.1 - v' i j w.2) +
          (f (i + 1) (j + 1) (h i (j + 1) w.1) - v' (i + 1) j (-h' i j w.2)) = 0
        rw [fh, map_sub, map_neg, ← hv' i j w.2]
        abel)
  have hw : totalD (coneRow h h') (coneColumn v v' f) (conePair x y) = 0 :=
    (totalD_conePair h v h' v' f x y).trans ((conePair_eq_iff.2
      ⟨hdx, funext fun i => funext fun j => sub_eq_zero.2 (hxy i j)⟩).trans
        (funext fun i => funext fun j => by cases j <;> rfl))
  obtain ⟨z, w, hz, -, hw, he⟩ := exists_eq_single_add_totalD' h1 h2 h3 hex (n := n)
    (x := conePair x y) (fun i j hij => by
      cases j with
      | zero => exact hx i 0 hij
      | succ j => exact Prod.ext (hx i (j + 1) hij) (hy i j (by omega))) hw
  obtain ⟨r, u, rfl⟩ := exists_eq_conePair w
  rw [h0 n z hz, Pi.single_zero, Pi.single_zero, zero_add, totalD_conePair, conePair_eq_iff] at he
  refine ⟨r, u, fun i j hij => ?_, fun i j hij => congrArg Prod.snd (hw i (j + 1) (by omega)),
    he.1.symm, fun i j => (congrFun (congrFun he.2 i) j).symm⟩
  cases j with
  | zero => exact hw i 0 hij
  | succ j => exact congrArg Prod.fst (hw i (j + 1) hij)

end Cone

/-- **A quasi-isomorphism gives an isomorphism of the cohomology** of the complexes `RΓ(X, A)`. -/
theorem nonempty_hypercohomology_equiv_of_isStalkQuasiIso (hd : ∀ q, d q ≫ d (q + 1) = 0)
    (he : ∀ q, e q ≫ e (q + 1) = 0) {φ : ∀ q, A q ⟶ B q} (hφ : ∀ q, φ q ≫ e q = d q ≫ φ (q + 1))
    (h : IsStalkQuasiIso d e φ) (n : ℕ) :
    Nonempty (Hypercohomology d n ≃ₗ[ℚ] Hypercohomology e n) := by
  let f (b q : ℕ) : (godement (A q) (b + 1)).obj (op ⊤) →ₗ[ℚ] (godement (B q) (b + 1)).obj (op ⊤) :=
    ((godementMap (φ q) (b + 1)).app (op ⊤)).hom
  let F := DerivedSections.map φ
  have fh b q x : f (b + 1) q (rowD A ⊤ b q x) = rowD B ⊤ b q (f b q x) :=
    (map_smul (f (b + 1) q) _ _).trans (congrArg ((-1 : ℚ) ^ q • ·) (congrArg
      (fun ψ => ψ.app (op ⊤) x) (godementMap_comp_godementCoboundary (φ q) (b + 1))).symm)
  have fv b q x : f b (q + 1) (columnD d ⊤ b q x) = columnD e ⊤ b q (f b q x) :=
    congrArg (fun ψ => ψ.app (op ⊤) x) ((godementMap_comp (d q) (φ (q + 1)) (b + 1)).symm.trans
      ((congrArg (godementMap · (b + 1)) (hφ q).symm).trans (godementMap_comp (φ q) (e q) (b + 1))))
  have hF x : F (DerivedSections.coboundary d x) = DerivedSections.coboundary e (F x) := by
    rw [← sectionsD_top, ← sectionsD_top]
    funext b q
    refine (map_add (f b q) _ _).trans (congrArg₂ (· + ·) ?_ ?_)
    · cases b with
      | zero => exact map_zero (f 0 q)
      | succ b => exact fh b q (x b q)
    · cases q with
      | zero => exact map_zero (f b 0)
      | succ q => exact fv b q (x b q)
  have hq b := isQuasiIso_discontinuous (isStalkQuasiIso_godementMap h b) ⊤
  let c := coneColumn (columnD d ⊤) (columnD e ⊤) fun b q => (f b q).toAddMonoidHom
  have h0 b (x : (godement (A 0) (b + 1)).obj (op ⊤)) (hx : c b 0 x = 0) : x = 0 :=
    (Submodule.mem_bot ℚ).1 ((hq b).1 0 x (congrArg Prod.fst hx)
      ((Submodule.mem_bot ℚ).2 (congrArg Prod.snd hx)))
  have hex b q x (hx : c b (q + 1) x = 0) : ∃ y, c b q y = x := by
    obtain ⟨x, y⟩ := x
    have hx1 : columnD d ⊤ b (q + 1) x = 0 := congrArg Prod.fst hx
    have hx2 : f b (q + 1) x - columnD e ⊤ b q y = 0 := congrArg Prod.snd hx
    obtain ⟨r, rfl⟩ := (hq b).1 (q + 1) x hx1 ⟨y, (sub_eq_zero.1 hx2).symm⟩
    obtain ⟨s, hs, hsy⟩ := (hq b).2 q (f b q r - y)
      ((map_sub (columnD e ⊤ b q) _ _).trans ((congrArg (· - _) (fv b q r).symm).trans hx2))
    have hd : columnD d ⊤ b q (r - s) = columnD d ⊤ b q r :=
      (map_sub (columnD d ⊤ b q) r s).trans (sub_eq_self.2 hs)
    cases q with
    | zero =>
      refine ⟨r - s, Prod.ext hd ((map_sub (f b 0) r s).trans (sub_eq_zero.1 ?_))⟩
      exact (sub_right_comm _ _ _).trans ((Submodule.mem_bot ℚ).1 hsy)
    | succ q =>
      obtain ⟨u, hu⟩ := hsy
      refine ⟨(r - s, u), Prod.ext hd ((congrArg₂ (· - ·) (map_sub (f b (q + 1)) r s) hu).trans ?_)⟩
      exact (congrArg _ (sub_right_comm _ _ _)).trans (sub_sub_cancel _ _)
  have key {n : ℕ} {x : DerivedSections A} {y : DerivedSections B}
      (hx : ∀ i j, i + j ≠ n → x i j = 0) (hy : ∀ i j, i + j + 1 ≠ n → y i j = 0)
      (hdx : DerivedSections.coboundary d x = 0) (hxy : F x = DerivedSections.coboundary e y) :
      ∃ r u, (∀ i j, i + j + 1 ≠ n → r i j = 0) ∧ (∀ i j, i + j + 2 ≠ n → u i j = 0) ∧
        DerivedSections.coboundary d r = x ∧ F r - DerivedSections.coboundary e u = y := by
    simp only [← sectionsD_top] at hdx hxy ⊢
    obtain ⟨r, u, hr, hu, hdr, hru⟩ := exists_totalD_eq_conePair rowD_rowD (columnD_columnD hd)
      rowD_columnD rowD_rowD (columnD_columnD he) rowD_columnD fh fv h0 hex hx hy hdx
      fun i j => congrFun (congrFun hxy i) j
    exact ⟨r, u, hr, hu, hdr, funext fun i => funext fun j => hru i j⟩
  refine nonempty_quotient_equiv F (fun x hx => ⟨?_, fun b q hb => ?_⟩)
    (fun x hx => ⟨?_, ?_⟩) fun y hy => ?_
  · exact (hF x).symm.trans ((congrArg F hx.1).trans (map_zero F))
  · exact (congrArg (f b q) (hx.2 b q hb)).trans (map_zero (f b q))
  · rintro ⟨u, hu, h⟩
    obtain ⟨r, -, hr, -, h, -⟩ := key (n := n) (fun i j hij => hx.2 i j (by omega))
      (fun i j hij => hu i j (by omega)) hx.1 h.symm
    exact ⟨r, fun b q hb => hr b q (by omega), h⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨F r, fun b q hb => (congrArg (f b q) (hr b q hb)).trans (map_zero (f b q)), (hF r).symm⟩
  · obtain ⟨r, u, hr, hu, hdr, h⟩ := key (n := n + 1) (x := 0) (y := y) (fun _ _ _ => rfl)
      (fun i j hij => hy.2 i j (by omega)) (map_zero _) ((map_zero F).trans hy.1.symm)
    refine ⟨r, ⟨hdr, fun b q hb => hr b q (by omega)⟩, -u, fun b q hb => ?_, ?_⟩
    · exact neg_eq_zero.2 (hu b q (by omega))
    · rw [map_neg, ← h, sub_sub_cancel_left]

/-- **Any flabby resolution of a complex** gives its cohomology: that of the global sections of a
complex `B` of flabby sheaves, if there is a quasi-isomorphism from `A` to `B`. -/
theorem nonempty_hypercohomology_equiv_of_isFlabby (hB : ∀ q, IsFlabby (B q))
    (hd : ∀ q, d q ≫ d (q + 1) = 0) (he : ∀ q, e q ≫ e (q + 1) = 0) {φ : ∀ q, A q ⟶ B q}
    (hφ : ∀ q, φ q ≫ e q = d q ≫ φ (q + 1)) (h : IsStalkQuasiIso d e φ) (n : ℕ) :
    Nonempty (Hypercohomology d n ≃ₗ[ℚ] Cohomology (fun q => ((e q).app (op ⊤)).hom) n) :=
  have ⟨f⟩ := nonempty_hypercohomology_equiv_of_isStalkQuasiIso hd he hφ h n
  have ⟨g⟩ := nonempty_hypercohomology_equiv hB he n
  ⟨f ≪≫ₗ g.symm⟩

/-! ### The canonical truncation -/

section Truncation

open DerivedSections Limits

variable (K : CochainComplex (RationalPresheaf X) ℕ) (m : ℤ) (q : ℕ)

instance : Mono ((truncationInclusion K m).f q) :=
  have _ U : Mono (((truncationInclusion K m).f q).app U) :=
    (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  NatTrans.mono_of_mono_app _

variable {m q}

/-- **In the degrees less than `m`** the truncation is the complex. -/
theorem isIso_truncationInclusion (h : q < m) : IsIso ((truncationInclusion K m).f q) :=
  (NatTrans.isIso_iff_isIso_app _).2 fun _ => (ConcreteCategory.isIso_iff_bijective _).2
    ⟨Subtype.val_injective, fun s => ⟨⟨s, fun h' => (h.not_gt h').elim, fun h' => (h.ne' h').elim⟩,
      rfl⟩⟩

/-- **In the degrees greater than `m`** the truncation is zero. -/
theorem isZero_truncation (h : m < q) : IsZero ((truncation K m).X q) :=
  (Functor.isZero_iff _).2 fun _ => ModuleCat.isZero_iff_subsingleton.2
    ⟨fun s t => Subtype.ext ((s.2.1 h).trans (t.2.1 h).symm)⟩

/-- **In the degree `m`** the truncation is the kernel of the differential. -/
theorem nonempty_isLimit_truncationInclusion (m : ℕ) :
    ∃ w : (truncationInclusion K m).f m ≫ K.d m (m + 1) = 0,
      Nonempty (IsLimit (KernelFork.ofι _ w)) := by
  refine ⟨NatTrans.ext (funext fun U => ModuleCat.hom_ext (LinearMap.ext fun s => s.2.2 rfl)),
    ⟨KernelFork.IsLimit.ofι' _ _ fun k hk => ⟨{
      app U := ModuleCat.ofHom ((k.app U).hom.codRestrict _ fun s => ⟨fun h => (lt_irrefl _ h).elim,
        fun _ => congrArg (fun φ => φ.app U s) hk⟩)
      naturality := fun U V i => ?_ }, ?_⟩⟩⟩
  · exact ModuleCat.hom_ext (LinearMap.ext fun s =>
      Subtype.ext (ConcreteCategory.congr_hom (k.naturality i) s))
  · rfl

variable {K} in
/-- **The universal property**: a map to `K` from a complex without terms in the degrees greater
than `m` comes from exactly one map to the truncation. -/
theorem existsUnique_comp_truncationInclusion {L : CochainComplex (RationalPresheaf X) ℕ}
    (hL : ∀ q : ℕ, m < q → IsZero (L.X q)) (φ : L ⟶ K) :
    ∃! ψ, ψ ≫ truncationInclusion K m = φ := by
  have hd (q : ℕ) (hq : m = q) : φ.f q ≫ K.d q (q + 1) = 0 := by
    rw [φ.comm, (hL (q + 1) (by push_cast; omega)).eq_of_src (φ.f (q + 1)) 0, comp_zero]
  let ψ q : L.X q ⟶ (truncation K m).X q :=
    { app U := ModuleCat.ofHom (((φ.f q).app U).hom.codRestrict _ fun s =>
        ⟨fun hq => congrArg (fun χ => χ.app U s) ((hL q hq).eq_of_src (φ.f q) 0),
          fun hq => congrArg (fun χ => χ.app U s) (hd q hq)⟩)
      naturality := fun U V i => ModuleCat.hom_ext (LinearMap.ext fun s =>
        Subtype.ext (ConcreteCategory.congr_hom ((φ.f q).naturality i) s)) }
  have hψ q : ψ q ≫ (truncationInclusion K m).f q = φ.f q := rfl
  refine ⟨{ f := ψ, comm' := fun q q' _ => ?_ }, ?_, fun χ hχ => ?_⟩
  · rw [← cancel_mono ((truncationInclusion K m).f q'), Category.assoc, Category.assoc, hψ,
      ← (truncationInclusion K m).comm, ← Category.assoc, hψ, φ.comm]
  · rfl
  · refine HomologicalComplex.hom_ext _ _ fun q => ?_
    rw [← cancel_mono ((truncationInclusion K m).f q), ← HomologicalComplex.comp_f, hχ]
    rfl

open ComplexShape in
/-- **Mathlib's canonical truncation** is the same, for complexes that start in the degree zero. -/
theorem exists_iso_truncLE :
    ∃ i : (truncation K m).extend embeddingUpNat ≅
      CochainComplex.truncLE (K.extend embeddingUpNat) m,
      i.hom ≫ CochainComplex.ιTruncLE _ m =
        HomologicalComplex.extendMap (truncationInclusion K m) _ := by
  let T : CochainComplex (RationalPresheaf X) ℤ := (truncation K m).extend embeddingUpNat
  let L : CochainComplex (RationalPresheaf X) ℤ := K.extend embeddingUpNat
  let φ : T ⟶ L := HomologicalComplex.extendMap (truncationInclusion K m) _
  have hT : T.IsStrictlyLE m := (T.isStrictlyLE_iff m).2 fun i hi => by
    by_cases h : ∃ q, embeddingUpNat.f q = i
    · obtain ⟨q, rfl⟩ := h
      exact (isZero_truncation K hi).of_iso ((truncation K m).extendXIso _ rfl)
    · exact (truncation K m).isZero_extend_X _ _ (by simpa using h)
  let α : T ⟶ L.truncLE m := inv (T.ιTruncLE m) ≫ CochainComplex.truncLEMap φ m
  have hα : α ≫ L.ιTruncLE m = φ := by
    rw [Category.assoc, CochainComplex.ιTruncLE_naturality, IsIso.inv_hom_id_assoc]
  obtain ⟨ψ, hψ, -⟩ := existsUnique_comp_truncationInclusion (m := m) (K := K)
    (L := (L.truncLE m).restriction embeddingUpNat)
    (fun q hq => (L.truncLE m).isZero_of_isStrictlyLE m q hq)
    (embeddingUpNat.homRestrict (L.ιTruncLE m))
  have hl : embeddingUpNat.HasLift ψ := fun j hj i hi => by
    refine ((L.truncLE m).isZero_of_isStrictlyGE 0 i ?_).eq_of_src _ _
    by_contra h
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 h)
    exact hj.notMem hi k rfl
  let β : L.truncLE m ⟶ T := embeddingUpNat.liftExtend ψ hl
  have hβ : β ≫ φ = L.ιTruncLE m := by
    refine (embeddingUpNat.homEquiv _ _).injective (Subtype.ext ?_)
    refine (embeddingUpNat.homRestrict_comp_extendMap β (truncationInclusion K m)).trans ?_
    rw [Embedding.homRestrict_liftExtend, hψ]
    rfl
  have : Mono (L.ιTruncLE m) :=
    inferInstanceAs (Mono (HomologicalComplex.ιTruncLE L (embeddingUpIntLE m)))
  have : Mono (truncationInclusion K m) :=
    HomologicalComplex.mono_of_mono_f _ fun _ => inferInstance
  refine ⟨⟨α, β, ?_, ?_⟩, hα⟩
  · refine (embeddingUpNat.homEquiv _ _).injective (Subtype.ext ?_)
    refine (cancel_mono (truncationInclusion K m)).1 ?_
    refine (embeddingUpNat.homRestrict_comp_extendMap (α ≫ β) _).symm.trans ?_
    refine Eq.trans ?_ (embeddingUpNat.homRestrict_comp_extendMap (𝟙 T) _)
    exact congrArg _ ((Category.assoc _ _ _).trans
      ((congrArg (α ≫ ·) hβ).trans (hα.trans (Category.id_comp _).symm)))
  · rw [← cancel_mono (L.ιTruncLE m), Category.assoc, hα, hβ, Category.id_comp]

/-- **The cohomology** of the truncation is that of the complex in the degrees up to `m`. -/
theorem quasiIsoAt_truncationInclusion (h : q ≤ m) : QuasiIsoAt (truncationInclusion K m) q := by
  obtain ⟨i, hi⟩ := exists_iso_truncLE (m := m) K
  have := CochainComplex.quasiIsoAt_ιTruncLE (K.extend ComplexShape.embeddingUpNat) m q h
  rw [← HomologicalComplex.quasiIsoAt_extendMap_iff _ ComplexShape.embeddingUpNat
    (j' := (q : ℤ)) rfl, ← hi]
  infer_instance

/-- **The truncation of a resolution of a sheaf** in the degree zero is the sheaf. -/
theorem exists_iso_truncation_godement (hF : TopCat.Presheaf.IsSheaf F) :
    let G : CochainComplex (RationalPresheaf X) ℕ := .of (fun q => godement F (q + 1))
      (fun q => godementCoboundary F (q + 1)) fun q => godementCoboundary_comp F (q + 1)
    ∃ i : F ≅ (truncation G 0).X 0,
      i.hom ≫ (truncationInclusion G 0).f 0 = godementCoboundary F 0 := by
  intro G
  have hd : G.d 0 1 = godementCoboundary F 1 := CochainComplex.of_d (fun q => godement F (q + 1))
    (fun q => godementCoboundary F (q + 1)) 0
  let f : F ⟶ (truncation G 0).X 0 :=
    { app U := ModuleCat.ofHom (((godementCoboundary F 0).app U).hom.codRestrict _ fun s =>
        ⟨fun h => (lt_irrefl _ h).elim, fun _ => (congrArg (fun φ : godement F 1 ⟶ godement F 2 =>
          φ.app U _) hd).trans (congrArg (fun φ => φ.app U s) (godementCoboundary_comp F 0))⟩)
      naturality := fun U V i => ModuleCat.hom_ext (LinearMap.ext fun s =>
        Subtype.ext (ConcreteCategory.congr_hom ((godementCoboundary F 0).naturality i) s)) }
  have hf : IsIso f := (NatTrans.isIso_iff_isIso_app _).2 fun U =>
    (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun s t h => injective_germs hF U.unop
      (congrArg Subtype.val h), fun t => by
        obtain ⟨s, hs, -⟩ := existsUnique_godementCoboundary_eq hF (U := U.unop) (t := t.1)
          ((congrArg (fun φ : godement F 1 ⟶ godement F 2 => φ.app U t.1) hd).symm.trans
            (t.2.2 rfl))
        exact ⟨s, Subtype.ext hs⟩⟩
  exact ⟨asIso f, rfl⟩

end Truncation

/-! ### The derived global sections of a truncated complex -/

/-- The complex `RΓ(X, τ≤m A)` as a part of `RΓ(X, A)`. -/
abbrev truncatedPart (hd : ∀ q, d q ≫ d (q + 1) = 0) (m : ℤ) : Submodule ℚ (DerivedSections A) :=
  LinearMap.range (DerivedSections.map (DerivedSections.truncationInclusion (.of A d hd) m).f)

/-- **The complex `RΓ(X, τ≤m A)`**: cochains that are zero in the terms above `m` and that the
coboundary of `A` kills in the term `m`. -/
theorem mem_truncatedPart_iff {hd : ∀ q, d q ≫ d (q + 1) = 0} {m : ℤ} {v : DerivedSections A} :
    v ∈ truncatedPart hd m ↔ ∀ b q : ℕ, (m < q → v b q = 0) ∧
      (m = q → DerivedSections.coefficientCoboundary d b q (v b q) = 0) :=
  DerivedSections.mem_range_map_truncationInclusion_of_iff hd

/-- The coboundary of a cochain in a term of `A` if the next term has no part of the cochain. -/
theorem coboundary_apply_succ {v : DerivedSections A} {q : ℕ} (h : ∀ b, v b (q + 1) = 0) (b : ℕ) :
    DerivedSections.coboundary d v b (q + 1) =
      DerivedSections.coefficientCoboundary d b q (v b q) := by
  rw [← sectionsD_top]
  cases b with
  | zero => exact zero_add _
  | succ b => exact (congrArg (· + _) ((congrArg _ (h b)).trans (map_zero _))).trans (zero_add _)

/-- **The truncation is a subcomplex.** -/
theorem coboundary_mem_truncation (hd : ∀ q, d q ≫ d (q + 1) = 0) {m : ℤ} {v : DerivedSections A}
    (hv : v ∈ truncatedPart hd m) : DerivedSections.coboundary d v ∈ truncatedPart hd m := by
  rw [mem_truncatedPart_iff] at hv ⊢
  have h {b q : ℕ} (hq : m < q) : DerivedSections.coboundary d v b q = 0 := by
    cases q with
    | zero =>
      have hv0 : v = 0 := funext fun b => funext fun q => (hv b q).1 (by omega)
      rw [hv0, map_zero]
      rfl
    | succ q =>
      rw [coboundary_apply_succ fun b => (hv b (q + 1)).1 hq]
      obtain h | h := (Int.lt_add_one_iff.1 (Nat.cast_succ (R := ℤ) q ▸ hq)).lt_or_eq
      · rw [(hv b q).1 h, map_zero]
      · exact (hv b q).2 h
  refine fun b q => ⟨h, fun hq => ?_⟩
  rw [← coboundary_apply_succ fun b => h (by push_cast; omega), coboundary_coboundary hd]
  rfl

/-- **The truncation contains all cocycles of the degrees up to `m`**, and each cochain of such a
degree whose coboundary it contains. -/
theorem mem_truncation_of_coboundary_mem (hd : ∀ q, d q ≫ d (q + 1) = 0) {m n : ℤ} (hn : n ≤ m)
    {v : DerivedSections A} (hv : v ∈ ofDegree A n)
    (hdv : DerivedSections.coboundary d v ∈ truncatedPart hd m) : v ∈ truncatedPart hd m := by
  rw [mem_truncatedPart_iff] at hdv ⊢
  intro b q
  refine ⟨fun h => hv b q (by omega), fun h => ?_⟩
  by_cases hb : (b : ℤ) + q = n
  · rw [← coboundary_apply_succ (fun b => hv b (q + 1) (by push_cast; omega))]
    exact (hdv b (q + 1)).1 (by push_cast; omega)
  · rw [hv b q hb, map_zero]

/-- **The truncation keeps the cohomology up to `m`**: if `A` is exact above `m`, then each cocycle
with finitely many terms is cohomologous to one in the truncation. -/
theorem exists_sub_coboundary_mem_truncation (hd : ∀ q, d q ≫ d (q + 1) = 0) {m : ℕ}
    (h : ∀ q, m ≤ q → IsStalkExact (d q) (d (q + 1))) (k : ℕ) {v : DerivedSections A}
    (hv : ∀ b q, m + k < q → v b q = 0) (hdv : DerivedSections.coboundary d v = 0) :
    ∃ u, v - DerivedSections.coboundary d u ∈ truncatedPart hd m := by
  induction k generalizing v with
  | zero =>
    refine ⟨0, mem_truncatedPart_iff.2 fun b q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
    · rw [map_zero, sub_zero, hv b q (by omega)]
    · rw [map_zero, sub_zero, ← coboundary_apply_succ fun b => hv b (q + 1) (by omega), hdv]
      rfl
  | succ k ih =>
    have hc b : DerivedSections.coefficientCoboundary d b (m + k + 1) (v b (m + k + 1)) = 0 := by
      rw [← coboundary_apply_succ fun b => hv b (m + k + 2) (by omega), hdv]
      rfl
    choose y hy using fun b => exists_columnD_eq (W := ⊤) (h (m + k) (by omega)) b _ (hc b)
    let u : DerivedSections A := fun b => Pi.single (m + k) (y b)
    have hu b q (hq : q ≠ m + k) : u b q = 0 := Pi.single_eq_of_ne hq _
    have hdu b q (hq : m + k < q) : DerivedSections.coboundary d u b q = v b q := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hq)
      rw [coboundary_apply_succ fun b => hu b (q + 1) (by omega)]
      obtain rfl | hq := (Nat.le_of_lt_succ hq).eq_or_lt
      · exact (congrArg _ (Pi.single_eq_same _ _)).trans (hy b)
      · rw [hu b q hq.ne', map_zero, hv b (q + 1) (by omega)]
    obtain ⟨w, hw⟩ := ih (v := v - DerivedSections.coboundary d u)
      (fun b q hq => sub_eq_zero.2 (hdu b q hq).symm)
      (by rw [map_sub, hdv, coboundary_coboundary hd, sub_zero])
    exact ⟨u + w, by rwa [map_add, ← sub_sub]⟩

/-- **The truncation has no cohomology above `m`**: if `A` is exact up to `m`, then each cocycle of
the truncation is the coboundary of one of its cochains. -/
theorem exists_coboundary_eq_of_mem_truncation (hd : ∀ q, d q ≫ d (q + 1) = 0) {m : ℕ}
    (h0 : ∀ x, Function.Injective ((stalkFunctor (ModuleCat ℚ) x).map (d 0)))
    (h : ∀ q < m, IsStalkExact (d q) (d (q + 1))) {v : DerivedSections A}
    (hv : v ∈ truncatedPart hd m) (hdv : DerivedSections.coboundary d v = 0) :
    ∃ u ∈ truncatedPart hd m, DerivedSections.coboundary d u = v := by
  rw [mem_truncatedPart_iff] at hv
  suffices ∀ k ≤ m, ∀ v : DerivedSections A, (∀ b q, k < q → v b q = 0) →
      (∀ b, DerivedSections.coefficientCoboundary d b k (v b k) = 0) →
      DerivedSections.coboundary d v = 0 →
      ∃ u ∈ truncatedPart hd m, DerivedSections.coboundary d u = v from
    this m le_rfl v (fun b q hq => (hv b q).1 (by omega)) (fun b => (hv b m).2 rfl) hdv
  intro k hk
  induction k with
  | zero =>
    intro v hv hc _
    refine ⟨0, zero_mem _, (map_zero _).trans (funext fun b => funext fun q => ?_)⟩
    cases q with
    | zero =>
      have h1 : IsStalkExact (0 : A 0 ⟶ A 0) (d 0) := isStalkExact_of_comp_eq_zero Limits.zero_comp
        fun x s hs => ⟨0, (map_zero _).trans (h0 x (hs.trans (map_zero _).symm)).symm⟩
      obtain ⟨r, hr⟩ := (h1.godementMap b).exists_discontinuousMap_eq (hc b)
      exact (congrArg (fun φ : _ ⟶ godement (A 0) (b + 1) => φ.app (op ⊤) r)
        (godementMap_zero (b + 1))).symm.trans hr
    | succ q => exact (hv b (q + 1) q.succ_pos).symm
  | succ k ih =>
    intro v hv hc hdv
    choose y hy using fun b => exists_columnD_eq (W := ⊤) (h k hk) b _ (hc b)
    let u : DerivedSections A := fun b => Pi.single k (y b)
    have hu b q (hq : q ≠ k) : u b q = 0 := Pi.single_eq_of_ne hq _
    have hdu b q (hq : k < q) : DerivedSections.coboundary d u b q = v b q := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hq)
      rw [coboundary_apply_succ fun b => hu b (q + 1) (by omega)]
      obtain rfl | hq := (Nat.le_of_lt_succ hq).eq_or_lt
      · exact (congrArg _ (Pi.single_eq_same _ _)).trans (hy b)
      · rw [hu b q hq.ne', map_zero, hv b (q + 1) (by omega)]
    have hvu b q (hq : k < q) : (v - DerivedSections.coboundary d u) b q = 0 :=
      sub_eq_zero.2 (hdu b q hq).symm
    have hdvu : DerivedSections.coboundary d (v - DerivedSections.coboundary d u) = 0 := by
      rw [map_sub, hdv, coboundary_coboundary hd, sub_zero]
    obtain ⟨w, hw, hwv⟩ := ih (by omega) _ hvu (fun b => by
      rw [← coboundary_apply_succ fun b => hvu b (k + 1) k.lt_succ_self, hdvu]
      rfl) hdvu
    refine ⟨u + w, add_mem (mem_truncatedPart_iff.2 fun b q => ?_) hw,
      by rw [map_add, hwv, add_sub_cancel]⟩
    have hq (hq : (m : ℤ) ≤ q) : u b q = 0 := hu b q (by omega)
    exact ⟨fun h => hq h.le, fun h => by rw [hq h.le, map_zero]⟩

/-- The complex `RΓ(X, τ≤m K)` is a part of `RΓ(X, K)`. -/
theorem injective_map_truncationInclusion (K : CochainComplex (RationalPresheaf X) ℕ) (m : ℤ) :
    Function.Injective (DerivedSections.map (DerivedSections.truncationInclusion K m).f) := by
  let T := (DerivedSections.truncation K m).X
  refine (injective_iff_map_eq_zero _).2 fun v hv => funext fun b => funext fun q => ?_
  have h : IsStalkExact (0 : T q ⟶ T q) ((DerivedSections.truncationInclusion K m).f q) :=
    isStalkExact_of_exists Limits.zero_comp fun U s hs _ hx => ⟨U, le_rfl, hx, 0,
      ((congrArg _ (Subtype.ext hs : s = 0)).trans (map_zero ((T q).map _).hom)).symm⟩
  obtain ⟨r, hr⟩ := (h.godementMap b).exists_discontinuousMap_eq (congrFun (congrFun hv b) q)
  exact hr.symm.trans (congrArg (fun φ : _ ⟶ godement (T q) (b + 1) => φ.app (op ⊤) r)
    (godementMap_zero (b + 1)))

variable (X) in
/-- The complex `ℚ → ℚ → …` with the maps zero. -/
def zeroMaps (_ : ℕ) : constantPresheaf X ⟶ constantPresheaf X := 0

/-- **A class that the truncation loses**: in the complex `ℚ → ℚ → …` with the maps zero the
constants of the degree `1` are a cocycle, and the truncation at `0` contains none of its class. -/
theorem exists_sub_coboundary_notMem_truncation [Nonempty X] :
    ∃ v ∈ derivedCocycles (zeroMaps X) 1, ∀ u,
      v - DerivedSections.coboundary (zeroMaps X) u ∉
        truncatedPart (d := zeroMaps X) (fun _ => Limits.zero_comp) 0 := by
  let s : (godement (constantPresheaf X) 1).obj (op ⊤) :=
    (godementCoboundary (constantPresheaf X) 0).app (op ⊤) (1 : ℚ)
  have hd b q t : columnD (zeroMaps X) ⊤ b q t = 0 :=
    congrArg (fun φ : _ ⟶ godement (constantPresheaf X) (b + 1) => φ.app (op ⊤) t)
      (godementMap_zero (b + 1))
  have hs : rowD (fun _ => constantPresheaf X) ⊤ 0 1 s = 0 := (congrArg ((-1 : ℚ) ^ 1 • ·) (congrArg
    (fun φ => φ.app (op ⊤) (1 : ℚ)) (godementCoboundary_comp (constantPresheaf X) 0))).trans
      (smul_zero _)
  refine ⟨Pi.single 0 (Pi.single 1 s), ⟨?_, fun b q h => ?_⟩, fun u hu => ?_⟩
  · refine (sectionsD_top (zeroMaps X) _).symm.trans ((totalD_single hs).trans ?_)
    rw [hd, Pi.single_zero, Pi.single_zero]
  · exact single_single_of_add_ne (K := fun b _ => (godement (constantPresheaf X) (b + 1)).obj
      (op ⊤)) (by omega) s
  · have hu0 : DerivedSections.coboundary (zeroMaps X) u 0 1 = 0 := by
      rw [← sectionsD_top]
      exact (zero_add _).trans (hd 0 0 _)
    have hs0 : s = 0 := (sub_eq_zero.1 ((mem_truncatedPart_iff.1 hu 0 1).1 one_pos)).trans hu0
    obtain ⟨V, hV, -, h⟩ := exists_restrict_eq_zero (F := constantPresheaf X) (U := ⊤)
      (x := Classical.arbitrary X) trivial (congrFun hs0 ⟨Classical.arbitrary X, trivial⟩)
    exact one_ne_zero (α := ℚ) h

end GodementSanity

end
