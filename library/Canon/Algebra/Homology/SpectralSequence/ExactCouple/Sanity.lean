import Canon.Algebra.Homology.SpectralSequence.ExactCouple
import Canon.Algebra.Homology.SpectralSequence.ExactCouple.Defs.Sanity
import Canon.Algebra.Homology.SpectralSequence.ExactCouple.Bigrading.Sanity

/-!
# Tests for the derived couple and the spectral sequence of an exact couple

The first page is `(E, j ∘ k)`; the pages of the derived couple are the later pages of the couple;
when `i = 0` the second page vanishes although the first differential need not; when `k = 0` every
differential vanishes and every page is isomorphic to `E` (the Bockstein couple of
`0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/2 ⟶ 0` has all pages `ℤ/2`).
-/

namespace ExactCoupleSpectralSanity

open CategoryTheory

universe u v

section General

variable {R : Type u} [Ring R] (C : ExactCouple.{u, v} R)

/-- The first page is the module `E` with the differential `j ∘ k`. -/
theorem page_one :
    (C.spectralSequence.page 1).X () = C.E ∧ (C.spectralSequence.page 1).d () () = C.k ≫ C.j :=
  ⟨rfl, rfl⟩

/-- The differential of the page `E^r` is `j^r ∘ k^r`, the maps of the `r`-th couple `C^(r)`,
which is obtained from `C` by deriving `r - 1` times. -/
theorem page_d (r : ℤ) (hr : 1 ≤ r) :
    (C.spectralSequence.page r).d () () =
      (C.iterDerived (r - 1).toNat).k ≫ (C.iterDerived (r - 1).toNat).j :=
  rfl

/-- Each differential squares to zero. -/
theorem d_comp_d (r : ℤ) (hr : 1 ≤ r) :
    (C.spectralSequence.page r).d () () ≫ (C.spectralSequence.page r).d () () = 0 :=
  HomologicalComplex.d_comp_d _ _ _ _

/-- Each page is the homology of the one before. -/
theorem nonempty_homology_iso (r : ℤ) (hr : 1 ≤ r) :
    Nonempty ((C.spectralSequence.page r).homology () ≅ (C.spectralSequence.page (r + 1)).X ()) :=
  ⟨C.spectralSequence.iso r (r + 1) ()⟩

theorem iterDerived_derived (n : ℕ) : C.derived.iterDerived n = C.iterDerived (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (C.derived.iterDerived n).derived = (C.iterDerived (n + 1)).derived
    rw [ih]

/-- The spectral sequence of the derived couple consists of the later pages of the spectral
sequence of the couple: its page `r` is the page `r + 1`. -/
theorem spectralSequence_derived_page (r : ℤ) (hr : 1 ≤ r) :
    C.derived.spectralSequence.page r = C.spectralSequence.page (r + 1) := by
  have h : (r + 1 - 1).toNat = (r - 1).toNat + 1 := by omega
  show (C.derived.iterDerived (r - 1).toNat).pageComplex =
    (C.iterDerived (r + 1 - 1).toNat).pageComplex
  rw [h, iterDerived_derived]

/-- If `i = 0` then the module `E'` of the derived couple is zero: every cycle of `j ∘ k` is a
boundary. -/
theorem subsingleton_derived_E_of_i_eq_zero (h : C.i = 0) : Subsingleton C.derived.E := by
  have hi : ∀ x : C.D, C.i.hom x = 0 := fun x => by rw [h]; rfl
  refine ⟨fun a b => ?_⟩
  have key : ∀ w : C.derivedE, w = 0 := by
    intro w
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    have hz : C.j.hom (C.k.hom z.1) = 0 := LinearMap.mem_ker.1 z.2
    obtain ⟨y, hy⟩ := (C.exact_ij _).1 hz
    have hk : C.k.hom z.1 = 0 := by rw [← hy, hi]
    obtain ⟨x, hx⟩ := (C.exact_jk _).1 hk
    obtain ⟨e, he⟩ := (C.exact_ki x).1 (hi x)
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨e, Subtype.ext ?_⟩
    show C.j.hom (C.k.hom e) = z.1
    rw [he, hx]
  exact (key a).trans (key b).symm

/-- If `i = 0` then the second page of the spectral sequence is zero. -/
theorem subsingleton_page_two_of_i_eq_zero (h : C.i = 0) :
    Subsingleton ((C.spectralSequence.page 2).X ()) :=
  subsingleton_derived_E_of_i_eq_zero C h

/-- The first page is not replaced by a later one: for a couple with `i = 0` and `E ≠ 0` it is
not zero, whereas the second page is. -/
theorem page_one_nontrivial_of_i_eq_zero :
    ∀ C : ExactCouple.{0, 0} ℤ, C.i = 0 → Nontrivial C.E →
      Nontrivial ((C.spectralSequence.page 1).X ()) :=
  fun _ _ h => h

/-- If `k = 0` then `k' = 0` in the derived couple. -/
theorem derived_k_eq_zero (h : C.k = 0) : C.derived.k = 0 := by
  ext w
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  refine Subtype.ext ?_
  show C.k.hom z.1 = 0
  rw [h]; rfl

/-- If `k = 0` then the differential `j ∘ k` is zero and `E' = H(E; 0)` is `E`. -/
noncomputable def derivedEEquivOfKEqZero (h : C.k = 0) : C.derived.E ≃ₗ[R] C.E :=
  have hd : ∀ e : C.E, C.j.hom (C.k.hom e) = 0 := fun e => by rw [h]; exact map_zero _
  have htop : LinearMap.ker C.shortComplex.g.hom = ⊤ :=
    eq_top_iff.2 fun e _ => LinearMap.mem_ker.2 (hd e)
  have hbot : LinearMap.range C.shortComplex.moduleCatToCycles = ⊥ :=
    eq_bot_iff.2 fun z ⟨e, he⟩ => (Submodule.mem_bot R).2 (he ▸ Subtype.ext (hd e))
  (Submodule.quotEquivOfEqBot _ hbot).trans ((LinearEquiv.ofEq _ ⊤ htop).trans Submodule.topEquiv)

/-- If `k = 0` then the spectral sequence collapses at once: every differential is zero and
every page is isomorphic to `E`. -/
theorem collapse_of_k_eq_zero (h : C.k = 0) (r : ℤ) (hr : 1 ≤ r) :
    (C.spectralSequence.page r).d () () = 0 ∧
      Nonempty ((C.spectralSequence.page r).X () ≃ₗ[R] C.E) := by
  have key : ∀ n : ℕ, (C.iterDerived n).k = 0 ∧ Nonempty ((C.iterDerived n).E ≃ₗ[R] C.E) := by
    intro n
    induction n with
    | zero => exact ⟨h, ⟨LinearEquiv.refl R C.E⟩⟩
    | succ n ih =>
      obtain ⟨hk, ⟨e⟩⟩ := ih
      exact ⟨derived_k_eq_zero _ hk, ⟨(derivedEEquivOfKEqZero _ hk).trans e⟩⟩
  obtain ⟨hk, he⟩ := key (r - 1).toNat
  refine ⟨?_, he⟩
  rw [page_d C r hr, hk]
  exact Limits.zero_comp

end General

section Examples

open ExactCoupleSanity

/-- The couple with `D = ℤ`, `E = ℤ × ℤ`, `i = 0`, `j x = (x, 0)`, `k (x, y) = y`: the first page
is `ℤ × ℤ` with the non-zero differential `(x, y) ↦ (y, 0)`, and the second page is zero. -/
theorem split_pages :
    Nontrivial (((split ℤ ℤ).spectralSequence.page 1).X ()) ∧
      ((split ℤ ℤ).spectralSequence.page 1).d () () ≠ 0 ∧
      Subsingleton (((split ℤ ℤ).spectralSequence.page 2).X ()) := by
  refine ⟨?_, fun h => ?_, subsingleton_page_two_of_i_eq_zero _ rfl⟩
  · change Nontrivial (ℤ × ℤ)
    infer_instance
  · have h1 := congrArg (fun f : (split ℤ ℤ).E ⟶ (split ℤ ℤ).E => f.hom ((0, 1) : ℤ × ℤ)) h
    have h2 : ((1 : ℤ), (0 : ℤ)) = 0 := h1
    exact one_ne_zero (congrArg Prod.fst h2)

/-- The Bockstein couple of `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/2 ⟶ 0`: every page of its spectral sequence is
`ℤ/2`, with zero differential. -/
theorem bockstein_pages (r : ℤ) (hr : 1 ≤ r) :
    (bockstein.spectralSequence.page r).d () () = 0 ∧
      Nonempty ((bockstein.spectralSequence.page r).X () ≃ₗ[ℤ] ZMod 2) :=
  collapse_of_k_eq_zero bockstein rfl r hr

end Examples

end ExactCoupleSpectralSanity

/-!
### The derived couple

`E' = Ker d / Im d` through the classes of cycles; the maps of the derived couple on elements,
`i' (i x) = i (i x)`, `j' (i x) = [j x]`, `k' [z] = k z`, and its differential
`d' [z] = [j y]` for `k z = i y`.  Examples: the couple `shift` on `ℤ × ℤ`, in which `d = 0` and
`d' ≠ 0`; the couple `split ℤ ℤ`, in which the complex `E ⟶ E ⟶ E` is exact and the derived
couple is zero; the Bockstein couple, in which `D' = 2ℤ` and `E'` is not zero.  The tests of the
differential `d = j ∘ k` and of the complex `E ⟶ E ⟶ E` are in
`Canon.Algebra.Homology.SpectralSequence.ExactCouple.Differential.Sanity` and
`Canon.Algebra.Homology.SpectralSequence.ExactCouple.ShortComplex.Sanity`.
-/

namespace ExactCoupleDerivedSanity

open CategoryTheory ExactCoupleSanity

universe u v

section General

variable {R : Type u} [Ring R] (C : ExactCouple.{u, v} R)

/-- `E'` is the homology of the short complex `E ⟶ E ⟶ E`. -/
theorem nonempty_homology_iso : Nonempty (C.shortComplex.homology ≅ C.derived.E) :=
  ⟨C.shortComplex.moduleCatHomologyIso⟩

/-- The class in `E' = Ker d / Im d` of an element `z` of `E` with `d z = 0`. -/
def cls (z : C.E) (hz : C.differential.hom z = 0) : C.derived.E :=
  (Submodule.Quotient.mk ⟨z, LinearMap.mem_ker.2 hz⟩ : C.derivedE)

/-- Every element of `E'` is the class of a cycle. -/
theorem exists_cls_eq (w : C.derived.E) : ∃ z hz, cls C z hz = w := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ (show C.derivedE from w)
  exact ⟨z, LinearMap.mem_ker.1 hz, rfl⟩

/-- Two cycles have the same class exactly when they differ by a boundary `d e`. -/
theorem cls_eq_cls_iff (z z' : C.E) (hz : C.differential.hom z = 0)
    (hz' : C.differential.hom z' = 0) :
    cls C z hz = cls C z' hz' ↔ ∃ e, C.differential.hom e = z - z' := by
  refine (Submodule.Quotient.eq _).trans ⟨?_, ?_⟩
  · rintro ⟨e, he⟩
    exact ⟨e, congrArg Subtype.val he⟩
  · rintro ⟨e, he⟩
    exact ⟨e, Subtype.ext he⟩

/-- The class map is additive and commutes with scalars. -/
theorem cls_add_smul (r : R) (z z' : C.E) (hz : C.differential.hom z = 0)
    (hz' : C.differential.hom z' = 0) :
    cls C (r • z + z') (by rw [map_add, map_smul, hz, hz', smul_zero, add_zero]) =
      r • cls C z hz + cls C z' hz' :=
  rfl

/-- `D' = i(D)` as a submodule of `D`, and `i'` is the restriction of `i`. -/
theorem derived_i_apply (x : C.D) (hx : x ∈ LinearMap.range C.i.hom) :
    C.derived.i.hom (⟨x, hx⟩ : LinearMap.range C.i.hom) =
      (⟨C.i.hom x, LinearMap.mem_range_self _ x⟩ : LinearMap.range C.i.hom) :=
  rfl

/-- `j'` sends `i x` to the class of `j x`. -/
theorem derived_j_apply (x : C.D) (h : C.differential.hom (C.j.hom x) = 0) :
    C.derived.j.hom (⟨C.i.hom x, LinearMap.mem_range_self _ x⟩ : LinearMap.range C.i.hom) =
      cls C (C.j.hom x) h := by
  show C.derivedJ ⟨C.i.hom x, LinearMap.mem_range_self _ x⟩ = _
  rw [ExactCouple.derivedJ, LinearMap.comp_apply]
  erw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

/-- `k'` sends the class of a cycle `z` to `k z`. -/
theorem derived_k_apply (z : C.E) (hz : C.differential.hom z = 0) :
    ((show LinearMap.range C.i.hom from C.derived.k.hom (cls C z hz)) : C.D) = C.k.hom z :=
  rfl

/-- The differential `d' = j' ∘ k'` of the derived couple sends the class of a cycle `z` with
`k z = i y` to the class of `j y`. -/
theorem derived_differential_apply (z : C.E) (hz : C.differential.hom z = 0) (y : C.D)
    (hy : C.k.hom z = C.i.hom y) (h : C.differential.hom (C.j.hom y) = 0) :
    C.derived.differential.hom (cls C z hz) = cls C (C.j.hom y) h := by
  have hk : C.derived.k.hom (cls C z hz) =
      (⟨C.i.hom y, LinearMap.mem_range_self _ y⟩ : LinearMap.range C.i.hom) :=
    Subtype.ext hy
  show C.derived.j.hom (C.derived.k.hom (cls C z hz)) = _
  rw [hk]
  exact derived_j_apply C y h

/-- If `i = 0` then `D' = 0`. -/
theorem subsingleton_derived_D (h : C.i = 0) : Subsingleton C.derived.D := by
  refine ⟨fun a b => ?_⟩
  have key : ∀ w : LinearMap.range C.i.hom, w = 0 := by
    rintro ⟨_, x, rfl⟩
    refine Subtype.ext ?_
    show C.i.hom x = 0
    rw [h]; rfl
  exact (key a).trans (key b).symm

end General

section Examples

/-- The couple with `D = E = ℤ × ℤ`, `i (a, b) = (0, a)`, `j (a, b) = (a, 0)` and
`k (u, v) = (0, v)`. -/
def shift : ExactCouple.{0, 0} ℤ where
  D := ModuleCat.of ℤ (ℤ × ℤ)
  E := ModuleCat.of ℤ (ℤ × ℤ)
  i := ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ ∘ₗ LinearMap.fst ℤ ℤ ℤ)
  j := ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ ∘ₗ LinearMap.fst ℤ ℤ ℤ)
  k := ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ ∘ₗ LinearMap.snd ℤ ℤ ℤ)
  exact_ij := by
    rintro ⟨a, b⟩
    change ((a, (0 : ℤ)) : ℤ × ℤ) = 0 ↔ ∃ x : ℤ × ℤ, ((0 : ℤ), x.1) = (a, b)
    rw [Prod.mk_eq_zero]
    exact ⟨fun h => ⟨(b, 0), by rw [h.1]⟩, fun ⟨_, h⟩ => ⟨(congrArg Prod.fst h).symm, rfl⟩⟩
  exact_jk := by
    rintro ⟨u, v⟩
    change (((0 : ℤ), v) : ℤ × ℤ) = 0 ↔ ∃ x : ℤ × ℤ, (x.1, (0 : ℤ)) = (u, v)
    rw [Prod.mk_eq_zero]
    exact ⟨fun h => ⟨(u, 0), by rw [h.2]⟩, fun ⟨_, h⟩ => ⟨rfl, (congrArg Prod.snd h).symm⟩⟩
  exact_ki := by
    rintro ⟨a, b⟩
    change (((0 : ℤ), a) : ℤ × ℤ) = 0 ↔ ∃ x : ℤ × ℤ, ((0 : ℤ), x.2) = (a, b)
    rw [Prod.mk_eq_zero]
    exact ⟨fun h => ⟨(0, b), by rw [h.2]⟩, fun ⟨_, h⟩ => ⟨rfl, (congrArg Prod.fst h).symm⟩⟩

/-- In `shift` the differential `d = j ∘ k` is zero. -/
theorem shift_differential : shift.differential = 0 :=
  rfl

/-- In `shift` the module `E'` is all of `E`: cycles with the same class are equal. -/
theorem shift_cls_injective (z z' : ℤ × ℤ) :
    cls shift z rfl = cls shift z' rfl ↔ z = z' := by
  exact (cls_eq_cls_iff shift z z' rfl rfl).trans
    ⟨fun ⟨_, he⟩ => sub_eq_zero.1 he.symm, fun h => ⟨0, (sub_eq_zero.2 h).symm⟩⟩

/-- In `shift`: `j' (0, a)` is the class of `(a, 0)`, as `(0, a) = i (a, 0)` and
`j (a, 0) = (a, 0)`. -/
theorem shift_derived_j (a : ℤ) :
    shift.derived.j.hom (⟨((0 : ℤ), a), ⟨(a, 0), rfl⟩⟩ : LinearMap.range shift.i.hom) =
      cls shift ((a, 0) : ℤ × ℤ) rfl :=
  derived_j_apply shift ((a, 0) : ℤ × ℤ) rfl

/-- In `shift`: `k'` sends the class of `(u, v)` to `(0, v)`. -/
theorem shift_derived_k (u v : ℤ) :
    (show LinearMap.range shift.i.hom from
      shift.derived.k.hom (cls shift ((u, v) : ℤ × ℤ) rfl)).1 = ((0, v) : ℤ × ℤ) :=
  rfl

/-- In `shift` the differential `d' = j' ∘ k'` of the derived couple sends the class of `(u, v)`
to the class of `(v, 0)`. -/
theorem shift_derived_differential (u v : ℤ) :
    shift.derived.differential.hom (cls shift ((u, v) : ℤ × ℤ) rfl) =
      cls shift ((v, 0) : ℤ × ℤ) rfl :=
  derived_differential_apply shift ((u, v) : ℤ × ℤ) rfl ((v, 0) : ℤ × ℤ) rfl rfl

/-- The differential of a derived couple need not vanish when that of the couple does. -/
theorem shift_derived_differential_ne_zero : shift.derived.differential ≠ 0 := by
  intro h
  have h1 := shift_derived_differential 0 1
  rw [h] at h1
  have h2 : cls shift ((1, 0) : ℤ × ℤ) rfl = cls shift ((0, 0) : ℤ × ℤ) rfl := h1.symm
  have h3 := (shift_cls_injective _ _).1 h2
  exact one_ne_zero (congrArg Prod.fst h3)

/-- In the couple `split ℤ ℤ` the complex `E ⟶ E ⟶ E` is exact, and the derived couple is
zero. -/
theorem split_derived :
    (split ℤ ℤ).shortComplex.Exact ∧ Subsingleton (split ℤ ℤ).derived.D ∧
      Subsingleton (split ℤ ℤ).derived.E := by
  refine ⟨?_, subsingleton_derived_D _ rfl,
    ExactCoupleSpectralSanity.subsingleton_derived_E_of_i_eq_zero _ rfl⟩
  rw [ShortComplex.moduleCat_exact_iff]
  rintro ⟨x, y⟩ h
  have hy : y = 0 := congrArg Prod.fst (show ((y, 0) : ℤ × ℤ) = 0 from h)
  exact ⟨((0, x) : ℤ × ℤ), show ((x, 0) : ℤ × ℤ) = (x, y) by rw [hy]⟩

/-- In the Bockstein couple `D' = 2ℤ` and `i'` sends `2x` to `4x`. -/
theorem bockstein_derived_i (x : ℤ) :
    (show LinearMap.range bockstein.i.hom from bockstein.derived.i.hom
      (⟨2 * x, ⟨x, rfl⟩⟩ : LinearMap.range bockstein.i.hom)).1 = (4 * x : ℤ) := by
  show (2 : ℤ) * (2 * x) = 4 * x
  ring

/-- In the Bockstein couple `j'` sends `2x` to the class of `x` modulo `2`, and the class of `1`
is not zero. -/
theorem bockstein_derived_j (x : ℤ) :
    bockstein.derived.j.hom (⟨2 * x, ⟨x, rfl⟩⟩ : LinearMap.range bockstein.i.hom) =
        cls bockstein ((x : ZMod 2)) rfl ∧
      cls bockstein (1 : ZMod 2) rfl ≠ 0 := by
  refine ⟨derived_j_apply bockstein x rfl, fun h => ?_⟩
  have h' : cls bockstein (1 : ZMod 2) rfl = cls bockstein (0 : ZMod 2) rfl := h
  obtain ⟨e, he⟩ := (cls_eq_cls_iff bockstein _ _ rfl rfl).1 h'
  have : (0 : ZMod 2) = 1 - 0 := he
  exact absurd this (by decide)

end Examples

end ExactCoupleDerivedSanity

/-!
### The bigradings of the derived couples

The differential of a bigraded couple has bidegree `deg j + deg k`; on the page `r` of a standardly
bigraded couple it has bidegree `(-r, r - 1)`.  The summand `D'_x` of the derived couple is
`i(D_{x - deg i})`.  For the two-step couple the first differential is zero and the second one,
of bidegree `(-2, 1)`, is not.
-/

namespace ExactCoupleBigradingSanity

open CategoryTheory ExactCoupleSanity ExactCoupleDerivedSanity

universe u v

section General

variable {R : Type u} [Ring R] {C : ExactCouple.{u, v} R}

/-- The differential `d = j ∘ k` of a bigraded exact couple is homogeneous of bidegree
`deg j + deg k`. -/
theorem map_differential_le {a b c : ℤ × ℤ} (B : C.Bigrading a b c) (x : ℤ × ℤ) :
    (B.gradeE x).map C.differential.hom ≤ B.gradeE (x + (b + c)) := by
  rintro _ ⟨e, he, rfl⟩
  rw [add_comm b c, ← add_assoc]
  exact B.map_j _ (Submodule.mem_map_of_mem (B.map_k x (Submodule.mem_map_of_mem he)))

/-- The differential of the page `r = n + 1` of a standardly bigraded exact couple has bidegree
`(-r, r - 1)`: `dʳ : Eʳ_{p,q} → Eʳ_{p-r,q+r-1}`. -/
theorem iter_map_differential_le (B : C.StandardBigrading) (n : ℕ) (p q : ℤ) :
    ((B.iter n).gradeE (p, q)).map (C.iterDerived n).differential.hom ≤
      (B.iter n).gradeE (p - (n + 1), q + n) := by
  have h := map_differential_le (B.iter n) (p, q)
  have e : ((p, q) : ℤ × ℤ) + ((-(n : ℤ), (n : ℤ)) + (-1, 0)) = (p - (n + 1), q + n) := by
    ext
    · simp; ring
    · simp
  rwa [e] at h

/-- The summand `D'_x` of the derived couple, read in `D`, is `i(D_{x - a})` for `a = deg i`: a
homogeneous element of degree `x` that lies in the image of `i` is the image of a homogeneous
element of degree `x - a`. -/
theorem map_subtype_derived_gradeD {a b c : ℤ × ℤ} (B : C.Bigrading a b c) (x : ℤ × ℤ) :
    (B.derived.gradeD x).map (LinearMap.range C.i.hom).subtype =
      (B.gradeD (x - a)).map C.i.hom := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨_, y, rfl⟩, hy, rfl⟩
    have hy' : C.i.hom y ∈ B.gradeD x := hy
    obtain ⟨y', hy'', h⟩ : ∃ y' ∈ B.gradeD (x - a),
        C.i.hom y - C.i.hom y' ∈ ⨆ (w) (_ : w ≠ x), B.gradeD w := by
      refine Submodule.iSup_induction B.gradeD (motive := fun y => ∃ y' ∈ B.gradeD (x - a),
          C.i.hom y - C.i.hom y' ∈ ⨆ (w) (_ : w ≠ x), B.gradeD w)
        (by rw [B.isInternal_D.submodule_iSup_eq_top]; exact Submodule.mem_top) (fun w y hy => ?_)
        ⟨0, zero_mem _, by rw [sub_self]; exact zero_mem _⟩ ?_
      · by_cases hw : w = x - a
        · exact ⟨y, hw ▸ hy, by rw [sub_self]; exact zero_mem _⟩
        · refine ⟨0, zero_mem _, ?_⟩
          rw [map_zero, sub_zero]
          exact Submodule.mem_iSup_of_mem (w + a) (Submodule.mem_iSup_of_mem
            (fun h => hw (eq_sub_of_add_eq h)) (B.map_i w (Submodule.mem_map_of_mem hy)))
      · rintro y₁ y₂ ⟨y₁', h₁, h₁'⟩ ⟨y₂', h₂, h₂'⟩
        refine ⟨y₁' + y₂', add_mem h₁ h₂, ?_⟩
        rw [map_add, map_add, add_sub_add_comm]
        exact add_mem h₁' h₂'
    have hx : C.i.hom y' ∈ B.gradeD x := by
      have := B.map_i _ (Submodule.mem_map_of_mem hy'')
      rwa [sub_add_cancel] at this
    have h0 : C.i.hom y - C.i.hom y' = 0 :=
      Submodule.disjoint_def.1 (B.isInternal_D.submodule_iSupIndep x) _ (sub_mem hy' hx) h
    exact ⟨y', hy'', (sub_eq_zero.1 h0).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨⟨C.i.hom y, LinearMap.mem_range_self _ y⟩, ?_, rfl⟩
    have := B.map_i _ (Submodule.mem_map_of_mem hy)
    rwa [sub_add_cancel] at this

/-- The bigrading of the first couple `C^(1) = C` is the given one, and that of `C^(n+2)` is
induced from that of `C^(n+1)` by `Bigrading.derived`. -/
theorem iter_grade (B : C.StandardBigrading) (n : ℕ) :
    ((B.iter 0).gradeD = B.gradeD ∧ (B.iter 0).gradeE = B.gradeE) ∧
      (B.iter (n + 1)).gradeD = (B.iter n).derived.gradeD ∧
      (B.iter (n + 1)).gradeE = (B.iter n).derived.gradeE :=
  ⟨⟨rfl, rfl⟩, rfl, rfl⟩

end General

/-- The first differential `j ∘ k` of the two-step couple is zero, so `E² = E¹`. -/
theorem twoStep_differential : twoStep.differential = 0 := by
  ext e
  rfl

/-- Value on the two-step couple: the second differential is not zero and has bidegree `(-2, 1)`.
The class of `(0, 1)`, of bidegree `(2, -1)`, is sent to the class of `(1, 0)`, of bidegree
`(0, 0)`, which is not zero. -/
theorem twoStep_second_differential :
    ∃ w ∈ (twoStepBigrading.iter 1).gradeE (2, -1),
      (twoStep.iterDerived 1).differential.hom w ∈ (twoStepBigrading.iter 1).gradeE (0, 0) ∧
        (twoStep.iterDerived 1).differential.hom w ≠ 0 := by
  have hd : twoStep.derived.differential.hom (cls twoStep ((0, 1) : ℤ × ℤ) rfl) =
      cls twoStep ((1, 0) : ℤ × ℤ) rfl :=
    derived_differential_apply twoStep _ rfl ((1, 0) : ℤ × ℤ) rfl rfl
  refine ⟨cls twoStep ((0, 1) : ℤ × ℤ) rfl, ?_, ?_, ?_⟩
  · exact ⟨⟨((0, 1) : ℤ × ℤ), LinearMap.mem_ker.2 rfl⟩, ⟨1, rfl⟩, rfl⟩
  · refine (congrArg (· ∈ _) hd).mpr ?_
    exact ⟨⟨((1, 0) : ℤ × ℤ), LinearMap.mem_ker.2 rfl⟩, ⟨1, rfl⟩, rfl⟩
  · refine (congrArg (· ≠ 0) hd).mpr fun h => ?_
    have h' : cls twoStep ((1, 0) : ℤ × ℤ) rfl = cls twoStep ((0, 0) : ℤ × ℤ) rfl := h
    obtain ⟨e, he⟩ := (cls_eq_cls_iff twoStep _ _ rfl rfl).1 h'
    rw [twoStep_differential] at he
    have h1 : (0 : ℤ) = 1 - 0 := congrArg Prod.fst he
    omega

end ExactCoupleBigradingSanity
