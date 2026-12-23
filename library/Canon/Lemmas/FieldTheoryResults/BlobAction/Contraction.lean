/-
A split injective quasi-isomorphism onto projective modules is a deformation retraction.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Module.Projective

/-!
# Contractions onto a subcomplex

A chain map `i : B ⟶ M` of complexes in non-negative degrees that has a linear left inverse in
each degree and is bijective on homology has, if the modules of `M` are projective, a chain map
`r` with `i ≫ r = 𝟙` and a homotopy from `r ≫ i` to the identity.

## Main results

* `FieldTheoryResults.BlobAction.exists_contraction`.
-/

open CategoryTheory

universe u

noncomputable section

namespace FieldTheoryResults.BlobAction

variable {R : Type u} [CommRing R] {B M : ChainComplex (ModuleCat.{u} R) ℕ}

/-- The differential out of degree zero vanishes. -/
theorem d_zero (X : ChainComplex (ModuleCat.{u} R) ℕ) (q : ℕ) (x : X.X 0) :
    (X.d 0 q).hom x = 0 := by
  rw [X.shape 0 q (by simp)]
  rfl

/-- Two differentials compose to zero on elements. -/
theorem d_d (X : ChainComplex (ModuleCat.{u} R) ℕ) (p q s : ℕ) (x : X.X p) :
    (X.d q s).hom ((X.d p q).hom x) = 0 := by
  rw [← ModuleCat.comp_apply, X.d_comp_d]
  rfl

/-- A chain map commutes with the differential on elements. -/
theorem d_hom_apply (i : B ⟶ M) (p q : ℕ) (b : B.X p) :
    (M.d p q).hom (i.f p b) = i.f q ((B.d p q).hom b) := by
  rw [← ModuleCat.comp_apply, i.comm p q]
  rfl

variable (i : B ⟶ M)

/-- The part of a contraction in degree `n` that the next degree uses: a retraction and a homotopy
that kills the image and gives the retraction up to a boundary on cycles. -/
structure PartialContraction (n : ℕ) where
  /-- The retraction. -/
  r : M.X n →ₗ[R] B.X n
  /-- The homotopy. -/
  H : M.X n →ₗ[R] M.X (n + 1)
  r_i : ∀ b, r (i.f n b) = b
  H_i : ∀ b, H (i.f n b) = 0
  on_cycles : ∀ x, (M.d n (n - 1)).hom x = 0 → (M.d (n + 1) n).hom (H x) = i.f n (r x) - x

variable {i} (l : ∀ n, M.X n →ₗ[R] B.X n) (hl : ∀ n b, l n (i.f n b) = b)

include hl in
/-- A split injective chain map is injective. -/
theorem injective_of_retraction (n : ℕ) : Function.Injective (i.f n : B.X n → M.X n) :=
  Function.LeftInverse.injective (hl n)

/-- A linear choice among the solutions of a surjective system, with given values on the image of
`i`. -/
theorem exists_linear_choice {n : ℕ} [Module.Projective R (M.X n)] {V : Type u} [AddCommGroup V]
    [Module R V] (hl : ∀ b, l n (i.f n b) = b) (P : Submodule R (M.X n × B.X n × V))
    (hP : ∀ x, ∃ y z, (x, y, z) ∈ P) (h0 : ∀ b, (i.f n b, b, 0) ∈ P) :
    ∃ (r : M.X n →ₗ[R] B.X n) (H : M.X n →ₗ[R] V),
      (∀ b, r (i.f n b) = b) ∧ (∀ b, H (i.f n b) = 0) ∧ ∀ x, (x, r x, H x) ∈ P := by
  let π : P →ₗ[R] M.X n := (LinearMap.fst R _ _).comp P.subtype
  have hπ : Function.Surjective π := fun x => by
    obtain ⟨y, z, h⟩ := hP x
    exact ⟨⟨(x, y, z), h⟩, rfl⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let p : M.X n →ₗ[R] M.X n := LinearMap.id - (i.f n).hom ∘ₗ l n
  have hp : ∀ b, p (i.f n b) = 0 := fun b => by
    simp [p, hl b]
  refine ⟨(LinearMap.fst R _ _) ∘ₗ (LinearMap.snd R _ _) ∘ₗ P.subtype ∘ₗ s ∘ₗ p + l n,
    (LinearMap.snd R _ _) ∘ₗ (LinearMap.snd R _ _) ∘ₗ P.subtype ∘ₗ s ∘ₗ p,
    fun b => by simp [hp b, hl b], fun b => by simp [hp b], fun x => ?_⟩
  have h1 : (s (p x)).1.1 = p x := congr($hs (p x))
  have h2 := P.add_mem (s (p x)).2 (h0 (l n x))
  convert h2 using 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show x = (s (p x)).1.1 + i.f n (l n x)
    rw [h1]
    simp [p]
  · simp
  · simp

variable [∀ n, Module.Projective R (M.X n)]
  (hsurj : ∀ n (x : M.X n), (M.d n (n - 1)).hom x = 0 →
    ∃ b y, (B.d n (n - 1)).hom b = 0 ∧ x = i.f n b + (M.d (n + 1) n).hom y)
  (hinj : ∀ n (b : B.X n), (B.d n (n - 1)).hom b = 0 →
    (∃ y, (M.d (n + 1) n).hom y = i.f n b) → ∃ y, (B.d (n + 1) n).hom y = b)

include hl hsurj in
/-- A contraction in degree zero. -/
theorem exists_contraction_zero : Nonempty (PartialContraction i 0) := by
  let P : Submodule R (M.X 0 × B.X 0 × M.X 1) := LinearMap.ker
    ((M.d 1 0).hom ∘ₗ LinearMap.snd R _ _ ∘ₗ LinearMap.snd R _ _ -
      (i.f 0).hom ∘ₗ LinearMap.fst R _ _ ∘ₗ LinearMap.snd R _ _ + LinearMap.fst R _ _)
  have hmem : ∀ x y z, (x, y, z) ∈ P ↔ (M.d 1 0).hom z = i.f 0 y - x := fun x y z => by
    simp only [P, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.fst_apply]
    rw [sub_add, sub_eq_zero]
  obtain ⟨r, H, hr, hH, h⟩ := exists_linear_choice l (hl 0) P (fun x => by
    obtain ⟨b, y, -, hx⟩ := hsurj 0 x (d_zero M _ x)
    refine ⟨b, -y, (hmem _ _ _).2 ?_⟩
    rw [map_neg, hx]
    abel) (fun b => (hmem _ _ _).2 (by simp))
  exact ⟨⟨r, H, hr, hH, fun x _ => (hmem _ _ _).1 (h x)⟩⟩

include hl hsurj hinj in
/-- A contraction in degree `n` extends to degree `n + 1`. -/
theorem exists_contraction_succ {n : ℕ} (c : PartialContraction i n) :
    ∃ c' : PartialContraction i (n + 1), ∀ x, (B.d (n + 1) n).hom (c'.r x) = c.r ((M.d (n + 1) n).hom x) ∧
      (M.d (n + 2) (n + 1)).hom (c'.H x) + c.H ((M.d (n + 1) n).hom x) =
        i.f (n + 1) (c'.r x) - x := by
  let P : Submodule R (M.X (n + 1) × B.X (n + 1) × M.X (n + 2)) :=
    LinearMap.ker ((B.d (n + 1) n).hom ∘ₗ LinearMap.fst R _ _ ∘ₗ LinearMap.snd R _ _ -
      c.r ∘ₗ (M.d (n + 1) n).hom ∘ₗ LinearMap.fst R _ _) ⊓
    LinearMap.ker ((M.d (n + 2) (n + 1)).hom ∘ₗ LinearMap.snd R _ _ ∘ₗ LinearMap.snd R _ _ +
      c.H ∘ₗ (M.d (n + 1) n).hom ∘ₗ LinearMap.fst R _ _ -
      ((i.f (n + 1)).hom ∘ₗ LinearMap.fst R _ _ ∘ₗ LinearMap.snd R _ _ - LinearMap.fst R _ _))
  have hmem : ∀ x y z, (x, y, z) ∈ P ↔ (B.d (n + 1) n).hom y = c.r ((M.d (n + 1) n).hom x) ∧
      (M.d (n + 2) (n + 1)).hom z + c.H ((M.d (n + 1) n).hom x) = i.f (n + 1) y - x :=
    fun x y z => by
    simp only [P, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.fst_apply, sub_eq_zero]
  obtain ⟨r, H, hr, hH, h⟩ := exists_linear_choice l (hl (n + 1)) P (fun x => by
    have hcyc := c.on_cycles _ (d_d M (n + 1) n (n - 1) x)
    have hrcyc : (B.d n (n - 1)).hom (c.r ((M.d (n + 1) n).hom x)) = 0 := by
      apply injective_of_retraction l hl
      rw [map_zero, ← d_hom_apply, sub_eq_iff_eq_add.1 hcyc.symm, map_add, d_d, d_d, add_zero]
    have hv : (M.d (n + 1) n).hom (x + c.H ((M.d (n + 1) n).hom x)) =
        i.f n (c.r ((M.d (n + 1) n).hom x)) := by
      rw [map_add, hcyc]
      abel
    obtain ⟨y, hy⟩ := hinj n _ hrcyc ⟨_, hv⟩
    obtain ⟨b, z, hb, hz⟩ := hsurj (n + 1) (x + c.H ((M.d (n + 1) n).hom x) - i.f (n + 1) y) (by
      change (M.d (n + 1) n).hom _ = 0
      rw [map_sub, hv, d_hom_apply, hy, sub_self])
    refine ⟨y + b, -z, (hmem _ _ _).2 ⟨?_, ?_⟩⟩
    · rw [map_add, hy, show (B.d (n + 1) n).hom b = 0 from hb, add_zero]
    · rw [map_neg, map_add]
      rw [eq_comm, ← eq_sub_iff_add_eq'] at hz
      rw [show (M.d (n + 2) (n + 1)).hom z = _ from hz]
      abel) (fun b => (hmem _ _ _).2 (by
      simp [d_hom_apply, c.r_i, c.H_i]))
  exact ⟨⟨r, H, hr, hH, fun x hx => by
    have h' := ((hmem _ _ _).1 (h x)).2
    rwa [show (M.d (n + 1) n).hom x = 0 from hx, map_zero, add_zero] at h'⟩,
    fun x => (hmem _ _ _).1 (h x)⟩

include hl hsurj hinj in
/-- A split injective map onto projective modules that is bijective on homology is a deformation
retraction. -/
theorem exists_contraction :
    ∃ r : M ⟶ B, i ≫ r = 𝟙 B ∧ Nonempty (Homotopy (r ≫ i) (𝟙 M)) := by
  choose next hnext using fun n c => exists_contraction_succ l hl hsurj hinj (n := n) c
  let c : ∀ n, PartialContraction i n := fun n =>
    Nat.rec (exists_contraction_zero l hl hsurj).some (fun n cn => next n cn) n
  have hc : ∀ n x, (B.d (n + 1) n).hom ((c (n + 1)).r x) = (c n).r ((M.d (n + 1) n).hom x) ∧
      (M.d (n + 2) (n + 1)).hom ((c (n + 1)).H x) + (c n).H ((M.d (n + 1) n).hom x) =
        i.f (n + 1) ((c (n + 1)).r x) - x := fun n x => hnext n (c n) x
  refine ⟨ChainComplex.ofHom (fun n => ModuleCat.ofHom (c n).r) (fun n => ?_), ?_, ⟨?_⟩⟩
  · ext x
    exact (hc n x).1
  · ext n b
    exact (c n).r_i b
  refine
    { hom := fun p q => if h : q = p + 1 then
        ModuleCat.ofHom (c p).H ≫ eqToHom (by rw [h]) else 0
      zero := fun p q h => dif_neg fun hq => h (by simp [hq])
      comm := fun n => ?_ }
  rcases n with _ | n
  · rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add, dif_pos rfl,
      eqToHom_refl, Category.comp_id]
    ext x
    have h := (c 0).on_cycles x (d_zero M _ x)
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_comp,
      ModuleCat.hom_add, ModuleCat.hom_id, ModuleCat.hom_ofHom, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.id_apply] at h ⊢
    rw [h, sub_add_cancel]
  · rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, dif_pos rfl, dif_pos rfl]
    simp only [eqToHom_refl, Category.comp_id]
    ext x
    have h := (hc n x).2
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_comp,
      ModuleCat.hom_add, ModuleCat.hom_id, ModuleCat.hom_ofHom, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.id_apply] at h ⊢
    rw [add_comm ((c n).H _), h, sub_add_cancel]

end FieldTheoryResults.BlobAction

end
