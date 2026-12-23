import Canon.Lemmas.ComplementaryLemmas.HomotopyColimit.Single
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The derived category of a polynomial ring has no sequential colimits

Let `x` be a nonzero element of a domain `R` such that only `0` is divisible by all powers of `x`,
for example the variable of a polynomial ring over a field. Then the sequence `R → R → ⋯` of
multiplications by `x` has a homotopy colimit in the derived category of `R`, the localisation
`R[1/x]`, but no colimit.
-/

open CategoryTheory Limits Pretriangulated DerivedCategory

universe u

namespace ComplementaryLemmas.Telescope

variable {R : Type u} [CommRing R] (x : R)

/-- Multiplication by `x`, the maps of the sequence `R → R → ⋯`. -/
def mulMap (_ : ℕ) : ModuleCat.of R R ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom (LinearMap.lsmul R R x)

/-- The localisation `R[1/x]`, as the colimit of the multiplications by `x`. -/
noncomputable abbrev awayModule : ModuleCat.{u} R := colimit (Functor.ofSequence (mulMap x))

/-- The element `r / x ^ n` of the localisation. -/
noncomputable def fracMap (n : ℕ) : R →ₗ[R] awayModule x :=
  (sequenceι (colimit.cocone (Functor.ofSequence (mulMap x))) n).hom

/-- Expanding a fraction by `x`. -/
lemma fracMap_succ (n : ℕ) (r : R) : fracMap x (n + 1) (x * r) = fracMap x n r :=
  congrArg (fun g : ModuleCat.of R R ⟶ awayModule x ↦ g r)
    (sequence_w (colimit.cocone (Functor.ofSequence (mulMap x))) n)

/-- Expanding a fraction by a power of `x`. -/
lemma fracMap_add (n m : ℕ) (r : R) : fracMap x (n + m) (x ^ m * r) = fracMap x n r := by
  induction m with
  | zero => simp
  | succ m ih => rw [← ih, ← fracMap_succ x (n + m), pow_succ', mul_assoc, Nat.add_assoc]

/-- Maps out of the localisation agree when they agree on fractions. -/
lemma awayModule_hom_ext {M : Type u} [AddCommGroup M] [Module R M] {g h : awayModule x →ₗ[R] M}
    (H : ∀ n r, g (fracMap x n r) = h (fracMap x n r)) : g = h := by
  have : ModuleCat.ofHom g = ModuleCat.ofHom h := colimit.hom_ext fun n ↦ by
    ext
    exact H n 1
  exact congrArg ModuleCat.Hom.hom this

/-- Every element of the localisation is a fraction. -/
lemma exists_fracMap (h : awayModule x) : ∃ n r, fracMap x n r = h := by
  have hmono : Monotone fun n ↦ LinearMap.range (fracMap x n) :=
    monotone_nat_of_le_succ fun n ↦ by
      rintro _ ⟨r, rfl⟩
      exact ⟨x * r, fracMap_succ x n r⟩
  have h0 : (⨆ n, LinearMap.range (fracMap x n)).mkQ = 0 := awayModule_hom_ext x fun n r ↦
    (Submodule.Quotient.mk_eq_zero _).2 (le_iSup (fun n ↦ LinearMap.range (fracMap x n)) n ⟨r, rfl⟩)
  have h1 : h ∈ ⨆ n, LinearMap.range (fracMap x n) :=
    (Submodule.Quotient.mk_eq_zero _).1 (congrArg (fun g ↦ g h) h0)
  obtain ⟨n, r, hr⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).1 h1
  exact ⟨n, r, hr⟩

variable [IsDomain R] {x} (hx : x ≠ 0)

include hx in
/-- Fractions with the same denominator are equal only if their numerators are. -/
lemma fracMap_injective (n : ℕ) : Function.Injective (fracMap x n) := by
  let K := FractionRing R
  have hx' : algebraMap R K x ≠ 0 := by simpa using hx
  let g (n : ℕ) : ModuleCat.of R R ⟶ ModuleCat.of R K :=
    ModuleCat.ofHom ((algebraMap R K x ^ n)⁻¹ • Algebra.linearMap R K)
  have hg (n : ℕ) : mulMap x n ≫ g (n + 1) = g n := by
    ext
    change (algebraMap R K x ^ (n + 1))⁻¹ * algebraMap R K (x * 1) =
      (algebraMap R K x ^ n)⁻¹ * algebraMap R K 1
    rw [mul_one, map_one, mul_one, pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hx', mul_one]
  refine Function.Injective.of_comp (f := (colimit.desc _ (sequenceCocone g hg)).hom) ?_
  have h (r : R) : (colimit.desc _ (sequenceCocone g hg)).hom (fracMap x n r) =
      (algebraMap R K x ^ n)⁻¹ * algebraMap R K r :=
    congrArg (fun g : ModuleCat.of R R ⟶ ModuleCat.of R K ↦ g r)
      (colimit.ι_desc (sequenceCocone g hg) n)
  intro r s hrs
  exact IsFractionRing.injective R K (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero n hx'))
    ((h r).symm.trans (hrs.trans (h s))))

include hx in
/-- The localisation has no torsion. -/
lemma eq_zero_or_of_smul_eq_zero {a : R} {h : awayModule x} (hah : a • h = 0) :
    a = 0 ∨ h = 0 := by
  obtain ⟨n, r, rfl⟩ := exists_fracMap x h
  rw [← map_smul, smul_eq_mul] at hah
  obtain h | h := mul_eq_zero.1 (fracMap_injective hx n (hah.trans (map_zero _).symm))
  · exact Or.inl h
  · exact Or.inr (by rw [h, map_zero])

include hx in
/-- Linear maps out of the localisation that agree at `1` are equal, if the target has no
`x`-torsion. -/
lemma awayModule_ext_one {g h : awayModule x →ₗ[R] awayModule x}
    (H : g (fracMap x 0 1) = h (fracMap x 0 1)) : g = h := by
  refine awayModule_hom_ext x fun n r ↦ ?_
  have hn : x ^ n • fracMap x n r = r • fracMap x 0 1 := by
    rw [← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, mul_one]
    simpa using fracMap_add x 0 n r
  have h1 : x ^ n • (g (fracMap x n r) - h (fracMap x n r)) = 0 := by
    rw [smul_sub, ← map_smul g, ← map_smul h, hn, map_smul, map_smul, H, sub_self]
  exact sub_eq_zero.1 ((eq_zero_or_of_smul_eq_zero hx h1).resolve_left (pow_ne_zero n hx))

include hx in
/-- The localisation has only trivial idempotent endomorphisms. -/
lemma idempotent_awayModule (e : awayModule x →ₗ[R] awayModule x) (he : e ∘ₗ e = e) :
    e = 0 ∨ e = LinearMap.id := by
  obtain ⟨m, a, ha⟩ := exists_fracMap x (e (fracMap x 0 1))
  have h1 : x ^ m • e (fracMap x 0 1) = a • fracMap x 0 1 := by
    rw [← ha, ← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, mul_one]
    simpa using fracMap_add x 0 m a
  have h2 : x ^ m • e (fracMap x 0 1) = a • e (fracMap x 0 1) := by
    have := congrArg e h1
    rwa [map_smul, map_smul, show e (e (fracMap x 0 1)) = e (fracMap x 0 1) from
      congrArg (fun g ↦ g (fracMap x 0 1)) he] at this
  obtain h | h := eq_zero_or_of_smul_eq_zero hx ((sub_smul _ _ _).trans (sub_eq_zero.2 h2))
  · refine Or.inr (awayModule_ext_one hx ?_)
    rw [← sub_eq_zero.1 h] at h1
    have h3 : x ^ m • (e (fracMap x 0 1) - fracMap x 0 1) = 0 := by
      rw [smul_sub, h1, sub_self]
    exact sub_eq_zero.1 ((eq_zero_or_of_smul_eq_zero hx h3).resolve_left (pow_ne_zero m hx))
  · exact Or.inl (awayModule_ext_one hx h)

omit [IsDomain R] in
/-- If only `0` is divisible by all powers of `x`, there are no maps from the localisation to
`R`. -/
lemma eq_zero_of_awayModule (hx' : ∀ a : R, (∀ n, x ^ n ∣ a) → a = 0)
    (g : awayModule x →ₗ[R] R) : g = 0 :=
  awayModule_hom_ext x fun n r ↦ hx' _ fun m ↦
    ⟨g (fracMap x (n + m) r), by
      rw [← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, fracMap_add]⟩

variable [HasDerivedCategory (ModuleCat.{u} R)]

include hx in
/-- **The derived category has no sequential colimits.** In the derived category of a domain the
sequence of multiplications by `x` has no colimit, if only `0` is divisible by all powers of
`x ≠ 0`. -/
theorem not_hasColimit_mul (hx' : ∀ a : R, (∀ n, x ^ n ∣ a) → a = 0) :
    ¬ HasColimit (Functor.ofSequence fun n ↦ (singleFunctor (ModuleCat.{u} R) 0).map
      (mulMap x n)) := by
  let S := singleFunctor (ModuleCat.{u} R) 0
  let c := colimit.cocone (Functor.ofSequence (mulMap x))
  have hs : (shortComplex c).ShortExact :=
    shortExact_shortComplex (colimit.isColimit _) eq_zero_of_forall_comp_π
  have hT := hs.singleTriangle_distinguished
  refine not_hasColimit_of_isWeakSequentialColimit (isWeakSequentialColimit_of_isHomotopyColimit _
    (isHomotopyColimit_modules (colimit.isColimit (Functor.ofSequence (mulMap x)))))
    (fun e he ↦ ?_) ⟨0, fun h0 ↦ ?_⟩ hs.singleδ (fun h0 ↦ ?_) fun n ↦ ?_
  · obtain ⟨e, rfl⟩ := S.map_surjective e
    have he' : e ≫ e = e := S.map_injective ((S.map_comp e e).trans he)
    obtain h | h := idempotent_awayModule hx e.hom (congrArg ModuleCat.Hom.hom he')
    · refine Or.inl ?_
      rw [show e = 0 from ModuleCat.hom_ext h]
      exact S.map_zero _ _
    · refine Or.inr ?_
      rw [show e = 𝟙 _ from ModuleCat.hom_ext h]
      exact S.map_id _
  · have h1 : sequenceι c 0 = 0 := S.map_injective (h0.trans (S.map_zero _ _).symm)
    exact one_ne_zero (fracMap_injective hx 0 ((congrArg (fun g : ModuleCat.of R R ⟶ c.pt ↦ g 1)
      h1).trans (map_zero _).symm))
  · -- a section of the telescope
    obtain ⟨s, hs'⟩ := Triangle.coyoneda_exact₃ _ hT (𝟙 _) ((Category.id_comp _).trans h0)
    obtain ⟨t, rfl⟩ := S.map_surjective s
    have ht : t ≫ (shortComplex c).g = 𝟙 _ :=
      S.map_injective ((S.map_comp _ _).trans (hs'.symm.trans (S.map_id _).symm))
    have ht0 : t = 0 := eq_zero_of_forall_comp_π t fun i ↦
      ModuleCat.hom_ext (eq_zero_of_awayModule hx' (t ≫ Sigma.π _ i).hom)
    rw [ht0, zero_comp] at ht
    have h1 : fracMap x 0 1 = 0 := (congrArg (fun g : c.pt ⟶ c.pt ↦ g (fracMap x 0 1)) ht).symm
    exact one_ne_zero (fracMap_injective hx 0 (h1.trans (map_zero _).symm))
  · have h1 : Sigma.ι (fun _ : ℕ ↦ ModuleCat.of R R) n ≫ (shortComplex c).g = sequenceι c n :=
      Sigma.ι_desc _ _
    have h2 : S.map (shortComplex c).g ≫ hs.singleδ = 0 := comp_distTriang_mor_zero₂₃ _ hT
    change S.map (sequenceι c n) ≫ hs.singleδ = 0
    rw [← h1, S.map_comp, Category.assoc, h2, comp_zero]

end ComplementaryLemmas.Telescope
