import Canon.RingTheory.FormalGroup.Cartier.Module
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.InitTail
import Mathlib.RingTheory.WittVector.Truncated

noncomputable section

namespace HT.Witnesses.RingTheory.FormalGroup.Cartier.Module

open WittVector

section Witt

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]

local notation "𝕎" => WittVector p

/-- `z ∈ Vⁿ W(A)` iff the first `n` coefficients of `z` vanish. -/
theorem memV_iff (n : ℕ) (z : 𝕎 A) :
    (∃ y, verschiebung^[n] y = z) ↔ ∀ i < n, z.coeff i = 0 :=
  ⟨fun ⟨y, hy⟩ _ hi ↦ hy ▸ iterate_verschiebung_coeff_eq_zero y hi,
    fun h ↦ ⟨_, (eq_iterate_verschiebung h).symm⟩⟩

/-- `x - y ∈ Vⁿ W(A)` iff `x` and `y` agree in the first `n` coefficients. -/
theorem sub_coeff_eq_zero_iff (n : ℕ) (x y : 𝕎 A) :
    (∀ i < n, (x - y).coeff i = 0) ↔ ∀ i < n, x.coeff i = y.coeff i := by
  rw [← mem_ker_truncate, RingHom.mem_ker, map_sub, sub_eq_zero, TruncatedWittVector.ext_iff]
  simp only [coeff_truncate]
  exact Fin.forall_iff

/-- `s = [s₀] + V(s₁, s₂, …)`. -/
theorem teichmuller_add_verschiebung (s : 𝕎 A) :
    teichmuller p (s.coeff 0) + verschiebung (s.shift 1) = s := by
  ext n
  rw [coeff_add_of_disjoint]
  · cases n with
    | zero => rw [teichmuller_coeff_zero, verschiebung_coeff_zero, add_zero]
    | succ n =>
      rw [teichmuller_coeff_pos p _ _ n.succ_pos, verschiebung_coeff_succ, shift_coeff, zero_add,
        add_comm]
  · intro n
    cases n with
    | zero => exact Or.inr (verschiebung_coeff_zero _)
    | succ n => exact Or.inl (teichmuller_coeff_pos p _ _ n.succ_pos)

/-- `s = Σ_{n < N} Vⁿ[sₙ] + V^N t` for some `t`. -/
theorem exists_eq_sum_add (N : ℕ) : ∀ s : 𝕎 A, ∃ t, s = ∑ n ∈ Finset.range N,
    verschiebung^[n] (teichmuller p (s.coeff n)) + verschiebung^[N] t := by
  induction N with
  | zero => exact fun s ↦ ⟨s, by simp⟩
  | succ N ih =>
    intro s
    obtain ⟨t, ht⟩ := ih (s.shift 1)
    refine ⟨t, ?_⟩
    conv_lhs => rw [← teichmuller_add_verschiebung s, ht]
    rw [map_add, map_sum, Finset.sum_range_succ', Function.iterate_succ_apply']
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, shift_coeff,
      Nat.add_comm 1]
    abel

variable (p A) [CharP A p]

theorem frobenius_teichmuller (a : A) :
    WittVector.frobenius (teichmuller p a) = teichmuller p (a ^ p) := by
  rw [frobenius_eq_map_frobenius, map_teichmuller, frobenius_def]

/-- The homotheties `⟨a⟩ x = [a] x` of `W(A)`. -/
def homothety : A →*₀ AddMonoid.End (𝕎 A) where
  toFun a := AddMonoidHom.mulLeft (teichmuller p a)
  map_zero' := AddMonoidHom.ext fun x ↦ by
    change teichmuller p 0 * x = 0
    rw [teichmuller_zero, zero_mul]
  map_one' := AddMonoidHom.ext fun x ↦ by
    change teichmuller p 1 * x = x
    rw [map_one, one_mul]
  map_mul' a b := AddMonoidHom.ext fun x ↦ by
    change teichmuller p (a * b) * x = teichmuller p a * (teichmuller p b * x)
    rw [map_mul, mul_assoc]

omit [CharP A p] in
theorem homothety_apply (a : A) (x : 𝕎 A) : homothety p A a x = teichmuller p a * x := rfl

/-- The `p`-typical Witt vectors `W(A)` over a ring `A` of characteristic `p`, with `V` the
Verschiebung, `f` the Frobenius and `⟨a⟩ = [a]·`, are a reduced `Cart_p(A)`-module (the
`p`-typical Cartier module `𝒞_p(𝔾̂_m; A)` of the multiplicative formal group, `V`-basis `{1}`).
See more: Hazewinkel, Formal Groups and Applications, Definition (27.7.20). -/
def wittCartierModule : ReducedPTypicalCartierModule p A (𝕎 A) where
  verschiebung := verschiebung
  frobenius := (WittVector.frobenius : 𝕎 A →+* 𝕎 A).toAddMonoidHom
  homothety := homothety p A
  frobenius_verschiebung := AddMonoidHom.ext fun x ↦ by
    change WittVector.frobenius (verschiebung x) = (p : AddMonoid.End (𝕎 A)) x
    rw [frobenius_verschiebung, AddMonoid.End.natCast_apply, nsmul_eq_mul, mul_comm]
  homothety_verschiebung a := AddMonoidHom.ext fun x ↦ by
    change teichmuller p a * verschiebung x = verschiebung (teichmuller p (a ^ p) * x)
    rw [← frobenius_teichmuller, mul_comm, ← verschiebung_mul_frobenius, mul_comm]
  frobenius_homothety a := AddMonoidHom.ext fun x ↦ by
    change WittVector.frobenius (teichmuller p a * x) =
      teichmuller p (a ^ p) * WittVector.frobenius x
    rw [map_mul, frobenius_teichmuller]
  homothety_add a b x N := by
    obtain ⟨t, ht⟩ := exists_eq_sum_add N (teichmuller p a + teichmuller p b)
    refine ⟨t * WittVector.frobenius^[N] x, ?_⟩
    change verschiebung^[N] (t * WittVector.frobenius^[N] x) =
      teichmuller p a * x + teichmuller p b * x - ∑ n ∈ Finset.range N, verschiebung^[n]
        (teichmuller p ((teichmuller p a + teichmuller p b).coeff n) *
          WittVector.frobenius^[n] x)
    rw [← iterate_verschiebung_mul_left]
    simp only [← iterate_verschiebung_mul_left]
    rw [← Finset.sum_mul]
    linear_combination (-x) * ht
  verschiebung_injective := verschiebung_injective p A
  separated x hx := by
    ext n
    obtain ⟨y, hy⟩ := hx (n + 1)
    rw [zero_coeff]
    exact (memV_iff (n + 1) x).1 ⟨y, hy⟩ n n.lt_succ_self
  complete s hs := by
    have step (n : ℕ) : ∀ i < n, (s (n + 1)).coeff i = (s n).coeff i := by
      obtain ⟨y, hy⟩ := hs n
      exact (sub_coeff_eq_zero_iff n _ _).1 ((memV_iff n _).1 ⟨y, hy⟩)
    have stable (n m : ℕ) (hnm : n ≤ m) : ∀ i < n, (s m).coeff i = (s n).coeff i := by
      induction m, hnm using Nat.le_induction with
      | base => exact fun _ _ ↦ rfl
      | succ m hnm ih => exact fun i hi ↦ (step m i (by omega)).trans (ih i hi)
    refine ⟨WittVector.mk p fun i ↦ (s (i + 1)).coeff i, fun n ↦ ?_⟩
    exact (memV_iff n _).2 ((sub_coeff_eq_zero_iff n _ _).2 fun i hi ↦ (stable (i + 1) n hi i
      i.lt_succ_self).symm)
  exists_basis := by
    refine ⟨{1}, fun x ↦ ?_, fun c ⟨y, hy⟩ ↦ ?_⟩
    · refine ⟨Finsupp.single ⟨1, rfl⟩ (x.coeff 0), ?_⟩
      rw [Finsupp.sum_single_index (by simp)]
      obtain ⟨y, hy⟩ := (memV_iff 1 (x - homothety p A (x.coeff 0) 1)).2
        ((sub_coeff_eq_zero_iff 1 _ _).2 fun i hi ↦ by
          rw [Nat.lt_one_iff.1 hi, homothety_apply, mul_one, teichmuller_coeff_zero])
      exact ⟨y, hy⟩
    · rw [Finsupp.unique_single c, Finsupp.sum_single_index (by simp)] at hy
      have h0 := (memV_iff 1 _).1 ⟨y, hy⟩ 0 one_pos
      have e1 : ((default : ({1} : Set (𝕎 A))) : 𝕎 A) = 1 := rfl
      rw [homothety_apply, e1, mul_one, teichmuller_coeff_zero] at h0
      rw [Finsupp.unique_single c, h0, Finsupp.single_zero]

/-- The Dieudonné–Cartier module `W(𝔽₂) ≅ ℤ₂` of `𝔾̂_m` over `𝔽₂`, a reduced `Cart_2(𝔽₂)`-module:
`V = 2·`, `f = id`, `⟨a⟩ = [a]·`.
See more: Hazewinkel, Formal Groups and Applications, Definition (27.7.20).
Catalogue: ht-def-reduced-cart-p-a-module-lazard. -/
def wittCartierModuleZModTwo : ReducedPTypicalCartierModule 2 (ZMod 2) (WittVector 2 (ZMod 2)) :=
  wittCartierModule 2 (ZMod 2)

end Witt

section PTypical

open MvPowerSeries InfiniteDimFormalGroup

universe u v

variable {B : Type*} [CommRing B] {I : Type*}

/-- A pair of substitutable families is substitutable. -/
theorem hasSubst_pair {f g : I → MvPowerSeries Unit B} (hf : HasSubst f) (hg : HasSubst g) :
    HasSubst (fun q : Fin 2 × I ↦ ![f, g] q.1 q.2) :=
  ⟨fun
    | (0, j) => hf.const_coeff j
    | (1, j) => hg.const_coeff j, fun d ↦
    (((hf.coeff_zero d).image (Prod.mk 0)).union ((hg.coeff_zero d).image (Prod.mk 1))).subset
      fun
        | (0, j), h => Or.inl ⟨j, h, rfl⟩
        | (1, j), h => Or.inr ⟨j, h, rfl⟩⟩

theorem hasSubst_rescale (c : Unit → B) {f : I → MvPowerSeries Unit B} (hf : HasSubst f) :
    HasSubst (fun i ↦ rescale c (f i)) := by
  simpa only [coe_substAlgHom, rescale_eq_subst] using hf.comp (HasSubst.smul_X c)

theorem hasSubst_subst₂ {P : I → MvPowerSeries (Fin 2 × I) B} (hP : HasSubst P)
    {f g : I → MvPowerSeries Unit B} (hf : HasSubst f) (hg : HasSubst g) :
    HasSubst (subst₂ P f g) := by
  have h := hP.comp (hasSubst_pair hf hg)
  simp only [coe_substAlgHom] at h
  exact h

/-- Rescaling `t ↦ ct` commutes with `P(f, g)`. -/
theorem rescale_subst₂ (P : I → MvPowerSeries (Fin 2 × I) B) {f g : I → MvPowerSeries Unit B}
    (hf : HasSubst f) (hg : HasSubst g) (c : Unit → B) :
    (fun i ↦ rescale c (subst₂ P f g i)) =
      subst₂ P (fun j ↦ rescale c (f j)) (fun j ↦ rescale c (g j)) := by
  funext i
  simp only [subst₂, rescale_eq_subst]
  rw [subst_comp_subst_apply (hasSubst_pair hf hg) (HasSubst.smul_X c)]
  congr 1
  funext q
  rcases q with ⟨k, j⟩
  fin_cases k <;> rfl

/-- Rescaling commutes with the iterated `F`-sums of (27.7.9). -/
theorem foldr_rescale (P : I → MvPowerSeries (Fin 2 × I) B) (hP : HasSubst P)
    (g : ℕ → I → MvPowerSeries Unit B) (hg : ∀ k, HasSubst (g k)) (c : Unit → B) (m : ℕ) :
    ∀ L : List ℕ, HasSubst (L.foldr (fun k σ ↦ subst₂ P (g k) σ) (g m)) ∧
      L.foldr (fun k σ ↦ subst₂ P (fun j ↦ rescale c (g k j)) σ) (fun j ↦ rescale c (g m j)) =
        fun i ↦ rescale c (L.foldr (fun k σ ↦ subst₂ P (g k) σ) (g m) i)
  | [] => ⟨hg m, rfl⟩
  | k :: L => by
    obtain ⟨h1, h2⟩ := foldr_rescale P hP g hg c m L
    refine ⟨hasSubst_subst₂ hP (hg k) h1, ?_⟩
    simp only [List.foldr_cons]
    rw [h2, rescale_subst₂ P (hg k) h1]

variable {A : Type u} [CommRing A]

/-- The series `χ(t) = at`, whose composition operator is the homothety `⟨a⟩`. -/
def homothetySeries (a : A) : Mor A Unit Unit :=
  ⟨fun _ ↦ C a * X (), fun _ ↦ by simp only [map_mul, constantCoeff_X, mul_zero],
    hasSubst_of_constantCoeff_zero fun _ ↦ by simp only [map_mul, constantCoeff_X, mul_zero]⟩

theorem map_subst_homothetySeries [Algebra A B] (a : A) (f : MvPowerSeries Unit A) :
    map (algebraMap A B) (f.subst (homothetySeries a).toFun) =
      rescale (fun _ ↦ algebraMap A B a) (map (algebraMap A B) f) := by
  rw [map_subst (homothetySeries a).hasSubst, rescale_eq_subst]
  congr 1
  funext s
  obtain ⟨⟩ := s
  simp [homothetySeries, Algebra.smul_def]
  rfl

theorem foldr_comp_homothety [Algebra A B] (a : A) (ζ : B) (P : I → MvPowerSeries (Fin 2 × I) B)
    (hP : HasSubst P) (γ : Mor A Unit I) (m : ℕ) (L : List ℕ) :
    L.foldr (fun k σ ↦ subst₂ P (fun i ↦ rescale (fun _ ↦ ζ ^ k)
        (map (algebraMap A B) (Mor.toFun (Mor.comp γ (homothetySeries a)) i))) σ)
      (fun i ↦ rescale (fun _ ↦ ζ ^ m)
        (map (algebraMap A B) (Mor.toFun (Mor.comp γ (homothetySeries a)) i))) =
    fun i ↦ rescale (fun _ ↦ algebraMap A B a) (L.foldr (fun k σ ↦ subst₂ P
      (fun i ↦ rescale (fun _ ↦ ζ ^ k) (map (algebraMap A B) (Mor.toFun γ i))) σ)
      (fun i ↦ rescale (fun _ ↦ ζ ^ m) (map (algebraMap A B) (Mor.toFun γ i))) i) := by
  have e (k : ℕ) (i : I) : rescale (fun _ ↦ ζ ^ k)
      (map (algebraMap A B) (Mor.toFun (Mor.comp γ (homothetySeries a)) i)) =
      rescale (fun _ ↦ algebraMap A B a)
        (rescale (fun _ ↦ ζ ^ k) (map (algebraMap A B) (Mor.toFun γ i))) := by
    change rescale _ (map _ ((Mor.toFun γ i).subst (homothetySeries a).toFun)) = _
    rw [map_subst_homothetySeries, rescale_rescale, rescale_rescale, mul_comm]
  simp only [e]
  exact (foldr_rescale P hP (fun k i ↦ rescale (fun _ ↦ ζ ^ k) (map (algebraMap A B)
    (Mor.toFun γ i))) (fun k ↦ hasSubst_rescale _ (γ.hasSubst.map _)) _ m L).2

/-- `⟨a⟩γ(t) = γ(at)` is `p`-typical when `γ` is. -/
theorem isPTypical_comp_homothety (p : ℕ) {F : InfiniteDimFormalGroup A I} (a : A)
    (γ : F.Curve) (hγ : γ.IsPTypical p) :
    Curve.IsPTypical (F := F) p (Mor.comp γ (homothetySeries a)) := by
  intro ℓ hℓ hne
  have h := hγ ℓ hℓ hne
  dsimp only
  refine (foldr_comp_homothety a _ _ (F.hasSubst_law.map _) _ _ _).trans (funext fun i ↦ ?_)
  exact (congrArg (rescale _) (congrFun h i)).trans (map_zero _)

/-- The homothety `⟨a⟩ ∈ Cart_p(A)`, `⟨a⟩γ(t) = γ(at)` on the `p`-typical curves of every
`F ∈ FGA`, natural in `F`.
See more: Hazewinkel, Formal Groups and Applications, (27.7.9). -/
def homothetyElement (p : ℕ) (a : A) : FGA.PTypicalCartierRing.{u, v} A p where
  app _ γ := ⟨Mor.comp γ.1 (homothetySeries a), isPTypical_comp_homothety p a γ.1 γ.2⟩
  naturality _ γ _ := Mor.ext (funext fun _ ↦
    subst_comp_subst_apply (Mor.hasSubst γ.1) (homothetySeries a).hasSubst _)

/-- The homothety `⟨-1⟩ ∈ Cart_2(ℤ)`, `γ(t) ↦ γ(-t)`, an element of the ring of operators of the
`2`-typical curve functor over `ℤ`.
See more: Hazewinkel, Formal Groups and Applications, (27.7.9).
Catalogue: ht-def-the-ring-cart-p-a. -/
def homothetyNegOneTwo : FGA.PTypicalCartierRing.{0, 0} ℤ 2 :=
  homothetyElement 2 (-1)

end PTypical

section Additive

open MvPowerSeries InfiniteDimFormalGroup CategoryTheory

universe u

variable (A : Type u) [CommRing A]

theorem subst_X_add_X {σ τ : Type*} {a : σ → MvPowerSeries τ A} (ha : HasSubst a) (i j : σ) :
    (X i + X j : MvPowerSeries σ A).subst a = a i + a j := by
  rw [← coe_substAlgHom ha, map_add, coe_substAlgHom, subst_X ha, subst_X ha]

theorem subst₂_additive {I τ : Type*} (f g : I → MvPowerSeries τ A) :
    subst₂ (fun i ↦ (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × I) A)) f g = f + g := by
  funext i
  have e : (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × I) A) =
      ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × I) A) :
        MvPowerSeries (Fin 2 × I) A) := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_X]
  simp only [subst₂]
  rw [e, subst_coe]
  simp only [Fin.isValue, map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply]

/-- The additive formal group law `𝔾̂_a^I`, `F(X, Y) = X + Y`, with index set `I` over `A`. -/
def addLaw (I : Type*) : InfiniteDimFormalGroup A I where
  law i := X (0, i) + X (1, i)
  modEqDegree_law _ _ _ := rfl
  hasSubst_law := by
    classical
    refine ⟨fun s ↦ ?_, fun d ↦ (d.support.finite_toSet.image Prod.snd).subset fun i hi ↦ ?_⟩
    · rw [map_add, constantCoeff_X, constantCoeff_X, add_zero]
      exact IsNilpotent.zero
    · by_contra hn
      apply hi
      rw [map_add, coeff_X, coeff_X, if_neg, if_neg, add_zero]
      · exact fun hd ↦ hn ⟨(1, i), by simp [hd], rfl⟩
      · exact fun hd ↦ hn ⟨(0, i), by simp [hd], rfl⟩
  assoc := by simp only [subst₂_additive, add_assoc]

instance (I : Type*) : (addLaw A I).IsComm :=
  ⟨by simp only [addLaw, subst₂_additive]; funext i; exact add_comm _ _⟩

/-- `𝔾̂_a` as an object of `FGA`. -/
def ga : FGA.{u, 0} A := ⟨Unit, addLaw A Unit⟩

/-- `𝔾̂_a²` as an object of `FGA`. -/
def ga2 : FGA.{u, 0} A := ⟨Fin 2, addLaw A (Fin 2)⟩

/-- The curves `𝒞(𝔾̂_a; A)`: series `γ(t)` with `γ(0) = 0`, under `γ +_F δ = γ + δ`. -/
def GaCurve : Type u := Mor A Unit Unit

variable {A}

theorem add_toFun {I J : Type*} (α β : Mor A I J) (j : J) :
    Mor.toFun (Mor.add (addLaw A J) α β) j = Mor.toFun α j + Mor.toFun β j :=
  subst_X_add_X A (α.pair β).hasSubst (0, j) (1, j)

/-- A curve from a series with zero constant term. -/
def mkCurve (f : Unit → MvPowerSeries Unit A) (hf : ∀ j, constantCoeff (f j) = 0) : GaCurve A :=
  (⟨f, hf, hasSubst_of_constantCoeff_zero hf⟩ : Mor A Unit Unit)

instance : Add (GaCurve A) := ⟨Mor.add (addLaw A Unit)⟩
instance : Zero (GaCurve A) := ⟨(0 : Mor A Unit Unit)⟩
instance : Neg (GaCurve A) :=
  ⟨fun x ↦ mkCurve (-Mor.toFun x) fun j ↦ by simp [Mor.constantCoeff_eq_zero x j]⟩
instance : Sub (GaCurve A) :=
  ⟨fun x y ↦ mkCurve (Mor.toFun x - Mor.toFun y) fun j ↦ by
    simp [Mor.constantCoeff_eq_zero x j, Mor.constantCoeff_eq_zero y j]⟩
instance : SMul ℕ (GaCurve A) :=
  ⟨fun n x ↦ mkCurve (n • Mor.toFun x) fun j ↦ by simp [Mor.constantCoeff_eq_zero x j]⟩
instance : SMul ℤ (GaCurve A) :=
  ⟨fun n x ↦ mkCurve (n • Mor.toFun x) fun j ↦ by simp [Mor.constantCoeff_eq_zero x j]⟩

/-- `𝒞(𝔾̂_a; A)` is an abelian group under `+_F` (the sum of series). -/
instance : AddCommGroup (GaCurve A) :=
  Function.Injective.addCommGroup (fun x : GaCurve A ↦ Mor.toFun x)
    (fun _ _ h ↦ Mor.ext h) rfl (fun x y ↦ funext (add_toFun x y)) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem gaCurve_add_toFun (x y : GaCurve A) (j : Unit) :
    Mor.toFun (x + y : GaCurve A) j = Mor.toFun x j + Mor.toFun y j :=
  add_toFun x y j

/-- The projection `𝔾̂_a² → 𝔾̂_a`, `X ↦ X_k`. -/
def projHom (k : Fin 2) : Hom (addLaw A (Fin 2)) (addLaw A Unit) where
  toFun _ := X k
  constantCoeff_eq_zero _ := constantCoeff_X _
  hasSubst := hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
  map_add := Mor.ext (funext fun _ ↦ by
    change (X k).subst (addLaw A (Fin 2)).law = Mor.toFun (Mor.add (addLaw A Unit) _ _) ()
    rw [add_toFun]
    change (X k).subst (addLaw A (Fin 2)).law =
      (X k).subst (Mor.var 0 : Mor A (Fin 2 × Fin 2) (Fin 2)).toFun +
        (X k).subst (Mor.var 1 : Mor A (Fin 2 × Fin 2) (Fin 2)).toFun
    rw [subst_X (addLaw A (Fin 2)).hasSubst_law, subst_X (Mor.var 0).hasSubst,
      subst_X (Mor.var 1).hasSubst]
    rfl)

/-- The sum `𝔾̂_a² → 𝔾̂_a`, `X ↦ X_0 + X_1`. -/
def sumHom : Hom (addLaw A (Fin 2)) (addLaw A Unit) where
  toFun _ := X 0 + X 1
  constantCoeff_eq_zero _ := by simp
  hasSubst := hasSubst_of_constantCoeff_zero fun _ ↦ by simp
  map_add := Mor.ext (funext fun _ ↦ by
    change (X 0 + X 1 : MvPowerSeries (Fin 2) A).subst (addLaw A (Fin 2)).law =
      Mor.toFun (Mor.add (addLaw A Unit) _ _) ()
    rw [add_toFun]
    change (X 0 + X 1 : MvPowerSeries (Fin 2) A).subst (addLaw A (Fin 2)).law =
      (X 0 + X 1 : MvPowerSeries (Fin 2) A).subst
          (Mor.var 0 : Mor A (Fin 2 × Fin 2) (Fin 2)).toFun +
        (X 0 + X 1 : MvPowerSeries (Fin 2) A).subst
          (Mor.var 1 : Mor A (Fin 2 × Fin 2) (Fin 2)).toFun
    rw [subst_X_add_X A (addLaw A (Fin 2)).hasSubst_law, subst_X_add_X A (Mor.var 0).hasSubst,
      subst_X_add_X A (Mor.var 1).hasSubst]
    change (X (0, 0) + X (1, 0)) + (X (0, 1) + X (1, 1)) =
      (X (0, 0) + X (0, 1)) + (X (1, 0) + X (1, 1) : MvPowerSeries (Fin 2 × Fin 2) A)
    abel)

/-- Naturality of an operator along a homomorphism, evaluated at a curve. -/
theorem app_comp (Q : FGA.CartierRing.{u, 0} A) {F G : FGA.{u, 0} A} (α : F ⟶ G)
    (γ : F.law.Curve) : NatTrans.app Q G (Mor.comp (Hom.toMor (α : Hom F.law G.law)) γ) =
      Mor.comp (Hom.toMor (α : Hom F.law G.law)) (NatTrans.app Q F γ) := by
  let a : Mor A F.ι G.ι := Hom.toMor (α : Hom F.law G.law)
  have h := ConcreteCategory.congr_hom (Q.naturality α) γ
  change NatTrans.app Q G (a.comp γ) = a.comp (NatTrans.app Q F γ) at h
  exact h

/-- The curve `(x(t), y(t))` of `𝔾̂_a²`. -/
def pairCurve (x y : GaCurve A) : Mor A Unit (Fin 2) :=
  ⟨fun k ↦ ![Mor.toFun x (), Mor.toFun y ()] k, fun k ↦ by
      fin_cases k
      · exact Mor.constantCoeff_eq_zero x ()
      · exact Mor.constantCoeff_eq_zero y (),
    hasSubst_of_constantCoeff_zero fun k ↦ by
      fin_cases k
      · exact Mor.constantCoeff_eq_zero x ()
      · exact Mor.constantCoeff_eq_zero y ()⟩

/-- The evaluation `Q ↦ Q_{𝔾̂_a}(γ)` of an operator on `𝒞(𝔾̂_a; A)`. -/
def ev (Q : FGA.CartierRing.{u, 0} A) (x : GaCurve A) : GaCurve A := NatTrans.app Q (ga A) x

/-- `(X₀ + X₁)(η) = η₀ + η₁` for a curve `η` of `𝔾̂_a²`. -/
theorem sum_comp (η : Mor A Unit (Fin 2)) :
    (Mor.comp (Hom.toMor sumHom) η : Mor A Unit Unit) =
      @HAdd.hAdd (GaCurve A) (GaCurve A) (GaCurve A) _ (Mor.comp (Hom.toMor (projHom 0)) η)
        (Mor.comp (Hom.toMor (projHom 1)) η) :=
  Mor.ext (funext fun _ ↦ (show (X 0 + X 1 : MvPowerSeries (Fin 2) A).subst η.toFun =
      (X 0 : MvPowerSeries (Fin 2) A).subst η.toFun + (X 1 : MvPowerSeries (Fin 2) A).subst η.toFun
    by rw [subst_X_add_X A η.hasSubst, subst_X η.hasSubst, subst_X η.hasSubst]).trans
    (gaCurve_add_toFun (Mor.comp (Hom.toMor (projHom 0)) η)
      (Mor.comp (Hom.toMor (projHom 1)) η) ()).symm)

/-- Every operator of `Cart(A)` is additive on `𝒞(𝔾̂_a; A)`: naturality along the sum and the
projections `𝔾̂_a² → 𝔾̂_a`. -/
theorem ev_add (Q : FGA.CartierRing.{u, 0} A) (x y : GaCurve A) :
    ev Q (x + y) = ev Q x + ev Q y := by
  have hs : x + y = Mor.comp (Hom.toMor (sumHom : Hom (addLaw A (Fin 2)) (addLaw A Unit)))
      (pairCurve x y) :=
    Mor.ext (funext fun _ ↦ (gaCurve_add_toFun x y ()).trans
      (subst_X_add_X A (Mor.hasSubst (pairCurve x y)) 0 1).symm)
  have hp (k : Fin 2) : (Mor.comp (Hom.toMor (projHom k : Hom (addLaw A (Fin 2))
      (addLaw A Unit))) (pairCurve x y) : Mor A Unit Unit) = ![x, y] k :=
    Mor.ext (funext fun _ ↦ by
      rw [show Mor.toFun (Mor.comp _ (pairCurve x y)) () =
        (X k).subst (Mor.toFun (pairCurve x y)) from rfl, subst_X (Mor.hasSubst (pairCurve x y))]
      fin_cases k <;> rfl)
  have e0 : ev Q x = Mor.comp (Hom.toMor (projHom 0 : Hom (addLaw A (Fin 2)) (addLaw A Unit)))
      (NatTrans.app Q (ga2 A) (pairCurve x y)) :=
    (congrArg (ev Q) (hp 0)).symm.trans
      (app_comp Q (F := ga2 A) (G := ga A) (projHom 0) (pairCurve x y))
  have e1 : ev Q y = Mor.comp (Hom.toMor (projHom 1 : Hom (addLaw A (Fin 2)) (addLaw A Unit)))
      (NatTrans.app Q (ga2 A) (pairCurve x y)) :=
    (congrArg (ev Q) (hp 1)).symm.trans
      (app_comp Q (F := ga2 A) (G := ga A) (projHom 1) (pairCurve x y))
  have es : ev Q (x + y) = Mor.comp (Hom.toMor (sumHom : Hom (addLaw A (Fin 2)) (addLaw A Unit)))
      (NatTrans.app Q (ga2 A) (pairCurve x y)) :=
    (congrArg (ev Q) hs).trans (app_comp Q (F := ga2 A) (G := ga A) sumHom (pairCurve x y))
  rw [e0, e1, es]
  exact sum_comp _

/-- `Cart(A)` acts on `𝒞(𝔾̂_a; A)` by evaluation, `Q • γ = Q_{𝔾̂_a}(γ)`. -/
instance : DistribMulAction (FGA.CartierRing.{u, 0} A) (GaCurve A) where
  smul := ev
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero Q := by
    have h := ev_add Q 0 0
    rw [add_zero] at h
    exact (add_eq_left.mp h.symm)
  smul_add := ev_add

/-- The curves `𝒞(𝔾̂_a; A)` of the additive formal group are a `Cart(A)`-module:
`(P + Q)γ = Pγ + Qγ` and `0γ = 0`.
See more: Hazewinkel, Formal Groups and Applications, Definition (26.1.7). -/
theorem isModule_gaCurve : FGA.CartierRing.IsModule.{u, 0, u} A (GaCurve A) where
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

/-- The `Cart(ℤ)`-module `𝒞(𝔾̂_a; ℤ)` of curves `γ(t) ∈ tℤ⟦t⟧` of the additive formal group.
See more: Hazewinkel, Formal Groups and Applications, Definition (26.1.7).
Catalogue: ht-def-reduced-cartier-module. -/
theorem isModule_gaCurve_int : FGA.CartierRing.IsModule.{0, 0, 0} ℤ (GaCurve ℤ) :=
  isModule_gaCurve

end Additive

section Reduced

open MvPowerSeries InfiniteDimFormalGroup CategoryTheory Filter Topology

universe u

variable {A : Type u} [CommRing A]

/-- The neighbourhoods of `α ∈ Mor(I, J)`: each coefficient vector is locally constant. -/
theorem nhds_mor {I J : Type*} (α : Mor A I J) :
    𝓝 α = ⨅ n : I →₀ ℕ, comap (fun β : Mor A I J ↦ fun j ↦ coeff n (β.toFun j))
      (pure fun j ↦ coeff n (α.toFun j)) := by
  change @nhds _ (⨅ n : I →₀ ℕ, TopologicalSpace.induced
    (fun β : Mor A I J ↦ fun j ↦ coeff n (β.toFun j)) ⊥) α = _
  rw [nhds_iInf]
  refine iInf_congr fun n ↦ ?_
  rw [@nhds_induced _ _ ⊥, @nhds_discrete _ ⊥ (@DiscreteTopology.mk (J → A) ⊥ rfl)]

theorem mem_nhds_mor {I J : Type*} (α : Mor A I J) (n : I →₀ ℕ) :
    {β : Mor A I J | ∀ j, coeff n (β.toFun j) = coeff n (α.toFun j)} ∈ 𝓝 α := by
  rw [nhds_mor]
  exact mem_iInf_of_mem n ⟨{fun j ↦ coeff n (α.toFun j)}, mem_pure.2 rfl,
    fun β hβ j ↦ congrFun (Set.mem_singleton_iff.1 hβ) j⟩

/-- The evaluation `Q ↦ Q(γ)` of an operator at a curve `γ` of `F`. -/
def evAt (Q : FGA.CartierRing.{u, 0} A) (F : FGA.{u, 0} A) (γ : F.law.Curve) : F.law.Curve :=
  NatTrans.app Q F γ

/-- Evaluation at a curve is continuous on `Cart(A)`. -/
theorem mem_nhds_cart (Q : FGA.CartierRing.{u, 0} A) (F : FGA.{u, 0} A) (γ : F.law.Curve)
    {s : Set F.law.Curve} (hs : s ∈ 𝓝 (evAt Q F γ)) :
    {P : FGA.CartierRing.{u, 0} A | evAt P F γ ∈ s} ∈ 𝓝 Q := by
  have hc : Continuous fun P : FGA.CartierRing.{u, 0} A ↦ evAt P F γ :=
    continuous_iInf_dom (continuous_iInf_dom continuous_induced_dom)
  exact hc.continuousAt.preimage_mem_nhds hs

/-- The `m`-th coefficient of a curve of `𝔾̂_a`. -/
def cf (m : ℕ) : GaCurve A →+ A where
  toFun γ := coeff (Finsupp.single () m) (Mor.toFun γ ())
  map_zero' := map_zero (coeff (Finsupp.single () m) : MvPowerSeries Unit A →ₗ[A] A)
  map_add' x y := by
    change coeff _ (Mor.toFun (x + y : GaCurve A) ()) = _
    rw [gaCurve_add_toFun, map_add]

theorem cf_apply (m : ℕ) (γ : GaCurve A) :
    cf m γ = coeff (Finsupp.single () m) (Mor.toFun γ ()) := rfl

theorem cf_zero_left (γ : GaCurve A) : cf 0 γ = 0 := by
  rw [cf_apply, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply]
  exact Mor.constantCoeff_eq_zero γ ()

theorem gaCurve_ext {x y : GaCurve A} (h : ∀ m, cf m x = cf m y) : x = y :=
  Mor.ext (funext fun _ ↦ MvPowerSeries.ext fun e ↦ by
    rw [Finsupp.unique_single e]
    exact h (e default))

/-- The topology of `𝒞(𝔾̂_a; A)`, that of `Mor(1, 1)`: the `t`-adic one. -/
instance : TopologicalSpace (GaCurve A) := inferInstanceAs (TopologicalSpace (Mor A Unit Unit))

theorem tendsto_gaCurve {ι : Type*} {l : Filter ι} {f : ι → GaCurve A} {γ : GaCurve A} :
    Tendsto f l (𝓝 γ) ↔ ∀ m : ℕ, ∀ᶠ x in l, cf m (f x) = cf m γ := by
  have e : 𝓝 γ = ⨅ n : Unit →₀ ℕ, comap (fun β : GaCurve A ↦ fun j : Unit ↦
      coeff n (Mor.toFun β j)) (pure fun j ↦ coeff n (Mor.toFun γ j)) :=
    nhds_mor (A := A) (I := Unit) (J := Unit) γ
  rw [e, tendsto_iInf]
  simp only [tendsto_comap_iff, tendsto_pure, Function.comp_def, funext_iff]
  refine ⟨fun h m ↦ (h (Finsupp.single () m)).mono fun x hx ↦ hx (), fun h e ↦ ?_⟩
  rw [Finsupp.unique_single e]
  exact (h (e default)).mono fun x hx u ↦ by cases u; exact hx

theorem eventually_cf (γ : GaCurve A) (m : ℕ) : ∀ᶠ δ in 𝓝 γ, cf m δ = cf m γ :=
  tendsto_gaCurve.1 tendsto_id m

instance : IsTopologicalAddGroup (GaCurve A) where
  continuous_add := continuous_iff_continuousAt.2 fun p ↦ tendsto_gaCurve.2 fun m ↦ by
    filter_upwards [(continuous_fst.tendsto p).eventually (eventually_cf p.1 m),
      (continuous_snd.tendsto p).eventually (eventually_cf p.2 m)] with q h1 h2
    rw [map_add, map_add, h1, h2]
  continuous_neg := continuous_iff_continuousAt.2 fun p ↦ tendsto_gaCurve.2 fun m ↦ by
    filter_upwards [eventually_cf p m] with q h
    rw [map_neg, map_neg, h]

/-- `𝔾̂_a^ℕ` as an object of `FGA`. -/
def gaNat : FGA.{u, 0} A := ⟨ℕ, addLaw A ℕ⟩

/-- The curve `Γ = (t, t², t³, …)` of `𝔾̂_a^ℕ`. -/
def univCurve : Mor A Unit ℕ where
  toFun i := X () ^ (i + 1)
  constantCoeff_eq_zero i := by simp
  hasSubst := ⟨fun i ↦ by simp, fun d ↦ (Set.finite_singleton (d () - 1)).subset fun i hi ↦ by
    by_contra h
    apply hi
    rw [coeff_X_pow, if_neg]
    rintro rfl
    simp at h⟩

open Classical in
/-- The linear series `Σ cᵢ Xᵢ` in the variables `Xᵢ`, `i ∈ ℕ`. -/
def linSeries (c : ℕ → A) : MvPowerSeries ℕ A := fun d ↦
  if h : ∃ i, d = Finsupp.single i 1 then c h.choose else 0

theorem coeff_linSeries_single (c : ℕ → A) (i : ℕ) :
    coeff (Finsupp.single i 1) (linSeries c) = c i := by
  have h : ∃ j, Finsupp.single i 1 = Finsupp.single j 1 := ⟨i, rfl⟩
  change linSeries c (Finsupp.single i 1) = c i
  simp only [linSeries]
  rw [dif_pos h, ← Finsupp.single_left_injective one_ne_zero (Exists.choose_spec h)]

theorem coeff_linSeries_of_not (c : ℕ → A) (d : ℕ →₀ ℕ) (h : ¬ ∃ i, d = Finsupp.single i 1) :
    coeff d (linSeries c) = 0 := by
  change linSeries c d = 0
  simp only [linSeries]
  rw [dif_neg h]

/-- `(Σ cᵢ Xᵢ)(η) = Σ cᵢ ηᵢ`, coefficientwise. -/
theorem coeff_subst_linSeries {τ : Type*} (c : ℕ → A) {η : ℕ → MvPowerSeries τ A}
    (hη : HasSubst η) (e : τ →₀ ℕ) :
    coeff e ((linSeries c).subst η) = ∑ᶠ i, c i * coeff e (η i) := by
  rw [coeff_subst hη, ← finsum_mem_univ, finsum_mem_inter_support_eq' _ _
    (Set.range fun i ↦ Finsupp.single i 1) ?_,
    finsum_mem_range (Finsupp.single_left_injective one_ne_zero)]
  · refine finsum_congr fun i ↦ ?_
    rw [coeff_linSeries_single, Finsupp.prod_single_index (h := fun s e ↦ η s ^ e) (pow_zero _),
      pow_one, smul_eq_mul]
  · intro d hd
    simp only [Set.mem_univ, Set.mem_range, true_iff]
    by_contra h
    apply hd
    rw [coeff_linSeries_of_not c d (fun ⟨i, hi⟩ ↦ h ⟨i, hi.symm⟩), zero_smul]

theorem finite_support_mul {τ : Type*} {η : ℕ → MvPowerSeries τ A} (hη : HasSubst η)
    (c : ℕ → A) (e : τ →₀ ℕ) : (Function.support fun i ↦ c i * coeff e (η i)).Finite :=
  (hη.coeff_zero e).subset fun i hi h ↦ hi (by simp [h])

theorem constantCoeff_linSeries (c : ℕ → A) : constantCoeff (linSeries c) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_linSeries_of_not]
  rintro ⟨i, hi⟩
  have := congrArg (fun d : ℕ →₀ ℕ ↦ d i) hi
  simp at this

/-- The homomorphism `𝔾̂_a^ℕ → 𝔾̂_a`, `X ↦ Σ cᵢ Xᵢ`. -/
def linHom (c : ℕ → A) : Hom (addLaw A ℕ) (addLaw A Unit) where
  toFun _ := linSeries c
  constantCoeff_eq_zero _ := constantCoeff_linSeries c
  hasSubst := hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_linSeries c
  map_add := Mor.ext (funext fun _ ↦ by
    change (linSeries c).subst (addLaw A ℕ).law = Mor.toFun (Mor.add (addLaw A Unit) _ _) ()
    rw [add_toFun]
    change (linSeries c).subst (addLaw A ℕ).law =
      (linSeries c).subst (Mor.var 0 : Mor A (Fin 2 × ℕ) ℕ).toFun +
        (linSeries c).subst (Mor.var 1 : Mor A (Fin 2 × ℕ) ℕ).toFun
    ext e
    rw [map_add, coeff_subst_linSeries c (addLaw A ℕ).hasSubst_law,
      coeff_subst_linSeries c (Mor.var 0).hasSubst, coeff_subst_linSeries c (Mor.var 1).hasSubst,
      ← finsum_add_distrib (finite_support_mul (Mor.var 0).hasSubst c e)
        (finite_support_mul (Mor.var 1).hasSubst c e)]
    refine finsum_congr fun i ↦ ?_
    change c i * MvPowerSeries.coeff e (X (0, i) + X (1, i)) =
      c i * MvPowerSeries.coeff e (X (0, i)) + c i * MvPowerSeries.coeff e (X (1, i))
    rw [map_add, mul_add])

/-- Every curve of `𝔾̂_a` is the image of `Γ` under a homomorphism `𝔾̂_a^ℕ → 𝔾̂_a`. -/
theorem comp_univCurve (γ : GaCurve A) :
    (Mor.comp (Hom.toMor (linHom fun i ↦ cf (i + 1) γ)) univCurve : Mor A Unit Unit) = γ := by
  refine Mor.ext (funext fun _ ↦ MvPowerSeries.ext fun e ↦ ?_)
  change MvPowerSeries.coeff e ((linSeries fun i ↦ cf (i + 1) γ).subst (univCurve (A := A)).toFun) =
    MvPowerSeries.coeff e (Mor.toFun γ ())
  rw [coeff_subst_linSeries _ (univCurve (A := A)).hasSubst, Finsupp.unique_single e]
  change ∑ᶠ i, cf (i + 1) γ * MvPowerSeries.coeff _ (X () ^ (i + 1) : MvPowerSeries Unit A) =
    cf (e default) γ
  rcases Nat.eq_zero_or_pos (e default) with h | h
  · rw [h, cf_zero_left]
    exact finsum_eq_zero_of_forall_eq_zero fun i ↦ by
      rw [coeff_X_pow, if_neg, mul_zero]
      intro hi
      simpa using congrArg (· ()) hi
  · have h1 : e default - 1 + 1 = e default := by omega
    rw [finsum_eq_single _ (e default - 1), coeff_X_pow, if_pos (by rw [h1]), mul_one, h1]
    intro i hi
    rw [coeff_X_pow, if_neg, mul_zero]
    intro hi'
    apply hi
    have := congrArg (· ()) hi'
    simp only [Finsupp.single_eq_same] at this
    omega

/-- The coefficients of `Q(Γ)`. -/
def wt (Q : FGA.CartierRing.{u, 0} A) (m i : ℕ) : A :=
  coeff (Finsupp.single () m) (Mor.toFun (evAt Q gaNat univCurve) i)

theorem finite_wt (Q : FGA.CartierRing.{u, 0} A) (m : ℕ) : {i | wt Q m i ≠ 0}.Finite :=
  (evAt Q gaNat univCurve : Mor A Unit ℕ).hasSubst.coeff_zero _

/-- `Q(γ)` from `Q(Γ)`: `coeff_m Q(γ) = Σᵢ γ_{i+1} coeff_m Q(Γ)ᵢ`, by naturality. -/
theorem cf_ev (Q : FGA.CartierRing.{u, 0} A) (γ : GaCurve A) (m : ℕ) :
    cf m (ev Q γ) = ∑ᶠ i, cf (i + 1) γ * wt Q m i := by
  have h := app_comp Q (F := gaNat) (G := ga A) (linHom fun i ↦ cf (i + 1) γ) univCurve
  have h' : ev Q γ = Mor.comp (Hom.toMor (linHom fun i ↦ cf (i + 1) γ))
      (NatTrans.app Q (gaNat (A := A)) univCurve) := by
    conv_lhs => rw [← comp_univCurve γ]
    exact h
  rw [h']
  exact coeff_subst_linSeries (fun i ↦ cf (i + 1) γ)
    (evAt Q gaNat univCurve : Mor A Unit ℕ).hasSubst
    (Finsupp.single () m)

instance : ContinuousSMul (FGA.CartierRing.{u, 0} A) (GaCurve A) where
  continuous_smul := continuous_iff_continuousAt.2 fun ⟨Q₀, γ₀⟩ ↦ tendsto_gaCurve.2 fun m ↦ by
    have hQ : ∀ᶠ Q in 𝓝 Q₀, ∀ i, wt Q m i = wt Q₀ m i :=
      mem_nhds_cart Q₀ gaNat univCurve (mem_nhds_mor _ (Finsupp.single () m))
    have hγ : ∀ᶠ γ in 𝓝 γ₀, ∀ i ∈ {i | wt Q₀ m i ≠ 0}, cf (i + 1) γ = cf (i + 1) γ₀ :=
      (finite_wt Q₀ m).eventually_all.2 fun i _ ↦ eventually_cf γ₀ (i + 1)
    filter_upwards [(continuous_fst.tendsto (Q₀, γ₀)).eventually hQ,
      (continuous_snd.tendsto (Q₀, γ₀)).eventually hγ] with p h1 h2
    change cf m (ev p.1 p.2) = cf m (ev Q₀ γ₀)
    rw [cf_ev, cf_ev]
    refine finsum_congr fun i ↦ ?_
    rw [h1 i]
    by_cases hi : wt Q₀ m i = 0
    · rw [hi, mul_zero, mul_zero]
    · rw [h2 i hi]

/-- The curve `c t`. -/
def lin (c : A) : GaCurve A :=
  mkCurve (fun _ ↦ C c * X ()) fun _ ↦ by simp

theorem cf_lin (c : A) (k : ℕ) : cf k (lin c) = if k = 1 then c else 0 := by
  change MvPowerSeries.coeff _ (C c * X () : MvPowerSeries Unit A) = _
  rw [coeff_C_mul, coeff_X]
  by_cases h : k = 1 <;> simp [h]

theorem lin_zero : lin (0 : A) = 0 :=
  gaCurve_ext fun m ↦ by rw [cf_lin, map_zero]; split_ifs <;> rfl

/-- `V_i` on `𝒞(𝔾̂_a; A)`: `coeff_k γ(tⁱ) = coeff_{k/i} γ` if `i ∣ k`, else `0`. -/
theorem cf_verschiebung (i : ℕ+) (x : GaCurve A) (k : ℕ) :
    cf k ((FGA.verschiebungOperator i : FGA.CartierRing.{u, 0} A) • x) =
      if (i : ℕ) ∣ k then cf (k / i) x else 0 :=
  PowerSeries.coeff_subst_X_pow i.ne_zero (Mor.toFun x ()) k

theorem cf_verschiebung_lin (i : ℕ+) (c : A) (k : ℕ) :
    cf k ((FGA.verschiebungOperator i : FGA.CartierRing.{u, 0} A) • lin c) =
      if k = (i : ℕ) then c else 0 := by
  rw [cf_verschiebung, cf_lin]
  by_cases hk : k = (i : ℕ)
  · rw [if_pos (hk ▸ dvd_rfl), hk, Nat.div_self i.pos, if_pos rfl, if_pos rfl]
  · rw [if_neg hk]
    split_ifs with h1 h2
    · exact absurd (by rw [← Nat.div_mul_cancel h1, h2, one_mul]) hk
    · rfl
    · rfl

/-- The curve `t`. -/
def tC : GaCurve A := mkCurve (fun _ ↦ X ()) fun _ ↦ constantCoeff_X ()

theorem homothety_tC (a : A) :
    (FGA.homothetyOperator a : FGA.CartierRing.{u, 0} A) • (tC : GaCurve A) = lin a :=
  Mor.ext (funext fun _ ↦ by
    change (X () : MvPowerSeries Unit A).subst (fun _ ↦ C a * X ()) = C a * X ()
    exact subst_X (hasSubst_of_constantCoeff_zero fun _ ↦ by simp) ())

theorem homothety_mem (a : A) (j : ({tC} : Set (GaCurve A))) :
    (FGA.homothetyOperator a : FGA.CartierRing.{u, 0} A) • (j : GaCurve A) = lin a := by
  rw [show (j : GaCurve A) = tC from j.2]
  exact homothety_tC a

/-- The `t`-adic subgroups `{γ | γ ≡ 0 mod tⁿ}`. -/
def tFilt (n : ℕ) : AddSubgroup (GaCurve A) where
  carrier := {γ | ∀ k < n, cf k γ = 0}
  add_mem' {x y} hx hy k hk := by rw [map_add, hx k hk, hy k hk, add_zero]
  zero_mem' _ _ := map_zero _
  neg_mem' {x} hx k hk := by rw [map_neg, hx k hk, neg_zero]

theorem mem_tFilt {n : ℕ} {x : GaCurve A} : x ∈ tFilt n ↔ ∀ k < n, cf k x = 0 := Iff.rfl

theorem isClosed_tFilt (n : ℕ) : IsClosed (tFilt (A := A) n : Set (GaCurve A)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro γ hγ
  simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_tFilt, not_forall] at hγ
  obtain ⟨k, hk, hne⟩ := hγ
  filter_upwards [eventually_cf γ k] with δ hδ
  exact fun hmem ↦ hne (hδ ▸ hmem k hk)

/-- `𝒞ⁿ(𝔾̂_a; A)` is the group of curves `γ ≡ 0 mod tⁿ`. -/
theorem mem_vFiltration (n : ℕ) (x : GaCurve A) :
    x ∈ FGA.CartierRing.vFiltration.{u, 0} A (GaCurve A) n ↔ x ∈ tFilt n := by
  constructor
  · refine fun hx ↦ AddSubgroup.topologicalClosure_minimal _ ?_ (isClosed_tFilt n) hx
    refine iSup₂_le fun i hi ↦ ?_
    rintro _ ⟨y, rfl⟩ k hk
    change cf k ((FGA.verschiebungOperator i : FGA.CartierRing.{u, 0} A) • y) = 0
    rw [cf_verschiebung]
    split_ifs with hd
    · rw [Nat.div_eq_of_lt (by omega), cf_zero_left]
    · rfl
  · intro hx
    let s : ℕ → GaCurve A := fun K ↦ ∑ k ∈ Finset.range K,
      (FGA.verschiebungOperator (Nat.succPNat k) : FGA.CartierRing.{u, 0} A) • lin (cf (k + 1) x)
    have hs (K : ℕ) : s K ∈ ⨆ (i : ℕ+) (_ : n ≤ (i : ℕ)), (DistribSMul.toAddMonoidHom (GaCurve A)
        (FGA.verschiebungOperator i : FGA.CartierRing.{u, 0} A)).range := by
      refine AddSubgroup.sum_mem _ fun k _ ↦ ?_
      by_cases hk : n ≤ k + 1
      · exact AddSubgroup.mem_iSup_of_mem (Nat.succPNat k) (AddSubgroup.mem_iSup_of_mem hk
          (AddMonoidHom.mem_range.2 ⟨_, rfl⟩))
      · rw [hx (k + 1) (by omega), lin_zero, smul_zero]
        exact zero_mem _
    have hT : Tendsto s atTop (𝓝 x) :=
      tendsto_gaCurve.2 fun m ↦ eventually_atTop.2 ⟨m, fun K hK ↦ by
        simp only [s, map_sum, cf_verschiebung_lin]
        rcases m with _ | j
        · rw [cf_zero_left]
          exact Finset.sum_eq_zero fun k _ ↦ if_neg (by rw [Nat.succPNat_coe]; omega)
        · rw [Finset.sum_eq_single j (fun b _ hb ↦ if_neg (by rw [Nat.succPNat_coe]; omega))
            (fun hj ↦ absurd (Finset.mem_range.2 (by omega)) hj),
            if_pos (by rw [Nat.succPNat_coe])]⟩
    show x ∈ (⨆ (i : ℕ+) (_ : n ≤ (i : ℕ)), (DistribSMul.toAddMonoidHom (GaCurve A)
        (FGA.verschiebungOperator i : FGA.CartierRing.{u, 0} A)).range).topologicalClosure
    rw [← SetLike.mem_coe, AddSubgroup.topologicalClosure_coe]
    exact mem_closure_of_tendsto hT (Eventually.of_forall hs)

/-- (ii): the `𝒞ⁿ` are a basis of neighbourhoods of `0` for the `t`-adic topology. -/
theorem hasBasis_gaCurve : (𝓝 (0 : GaCurve A)).HasBasis (fun _ ↦ True)
    fun n ↦ (FGA.CartierRing.vFiltration.{u, 0} A (GaCurve A) n : Set (GaCurve A)) := by
  have e : 𝓝 (0 : GaCurve A) = ⨅ n, 𝓟 (tFilt (A := A) n : Set (GaCurve A)) := by
    refine le_antisymm (le_iInf fun n ↦ le_principal_iff.2 ?_) ?_
    · have := (Set.finite_lt_nat n).eventually_all.2 fun k _ ↦ eventually_cf (0 : GaCurve A) k
      filter_upwards [this] with δ hδ k hk
      rw [hδ k hk, map_zero]
    · exact tendsto_id'.1 (tendsto_gaCurve.2 fun m ↦ mem_iInf_of_mem (m + 1)
        (mem_principal.2 fun δ hδ ↦ by
          change cf m δ = cf m 0
          rw [hδ m m.lt_succ_self, map_zero]))
  have hv : (fun n ↦ (FGA.CartierRing.vFiltration.{u, 0} A (GaCurve A) n : Set (GaCurve A))) =
      fun n ↦ (tFilt (A := A) n : Set (GaCurve A)) :=
    funext fun n ↦ Set.ext (mem_vFiltration n)
  rw [hv, e]
  exact hasBasis_iInf_principal (Antitone.directed_ge fun a b hab δ hδ k hk ↦
    hδ k (lt_of_lt_of_le hk hab))

theorem wt_zero (m i : ℕ) : wt (0 : FGA.CartierRing.{u, 0} A) m i = 0 :=
  map_zero (MvPowerSeries.coeff (Finsupp.single () m) : MvPowerSeries Unit A →ₗ[A] A)

/-- The curve with coefficients `a`. -/
def ofCoeffs (a : ℕ → A) (h : a 0 = 0) : GaCurve A :=
  mkCurve (fun _ ↦ (fun e ↦ a (e ()) : MvPowerSeries Unit A)) fun _ ↦ by
    change a ((0 : Unit →₀ ℕ) ()) = 0
    exact h

theorem cf_ofCoeffs (a : ℕ → A) (h : a 0 = 0) (m : ℕ) : cf m (ofCoeffs a h) = a m := by
  change a ((Finsupp.single () m) ()) = a m
  rw [Finsupp.single_eq_same]

/-- (i): `Σ xᵢyᵢ` converges when `xᵢ → 0` (uniformly, through `Q(Γ)`). -/
theorem summable_gaCurve {ι : Type*} (x : ι → FGA.CartierRing.{u, 0} A) (y : ι → GaCurve A)
    (hx : Tendsto x cofinite (𝓝 0)) : Summable fun i ↦ x i • y i := by
  have hfin (m : ℕ) : (Function.support fun i ↦ cf m (x i • y i)).Finite := by
    have h0 : ∀ᶠ i in cofinite, ∀ j, wt (x i) m j = wt 0 m j :=
      hx.eventually (mem_nhds_cart 0 gaNat univCurve (mem_nhds_mor _ (Finsupp.single () m)))
    refine (Filter.eventually_cofinite.1 h0).subset fun i hi hall ↦ hi ?_
    change cf m (ev (x i) (y i)) = 0
    rw [cf_ev]
    exact finsum_eq_zero_of_forall_eq_zero fun j ↦ by rw [hall j, wt_zero, mul_zero]
  refine ⟨ofCoeffs (fun m ↦ ∑ᶠ i, cf m (x i • y i))
    (finsum_eq_zero_of_forall_eq_zero fun i ↦ cf_zero_left _), ?_⟩
  change Tendsto (fun S : Finset ι ↦ ∑ i ∈ S, x i • y i) atTop (𝓝 _)
  refine tendsto_gaCurve.2 fun m ↦ eventually_atTop.2 ⟨(hfin m).toFinset, fun S hS ↦ ?_⟩
  rw [map_sum, cf_ofCoeffs, finsum_eq_sum_of_support_subset _
    (fun i hi ↦ hS ((hfin m).mem_toFinset.2 hi))]

/-- The curves `𝒞(𝔾̂_a; A)` of the additive formal group, with the `t`-adic topology, are a
reduced `Cart(A)`-module: `𝒞ⁿ = tⁿA⟦t⟧ ∩ 𝒞`, and `𝒞/𝒞² ≅ A` is free on the class of `t`.
See more: Hazewinkel, Formal Groups and Applications, Definition (26.1.7). -/
theorem isReduced_gaCurve : FGA.CartierRing.IsReduced.{u, 0, u} A (GaCurve A) where
  toIsModule := isModule_gaCurve
  summable := summable_gaCurve
  hasBasis := hasBasis_gaCurve
  verschiebung_smul_mem_iff m x := by
    rw [mem_vFiltration, mem_vFiltration, mem_tFilt, mem_tFilt]
    have hm := m.pos
    constructor
    · intro h k hk
      rcases Nat.lt_succ_iff.1 hk |>.lt_or_eq with hk | rfl
      · rw [Nat.lt_one_iff.1 hk, cf_zero_left]
      · have := h m (by omega)
        rwa [cf_verschiebung, if_pos dvd_rfl, Nat.div_self hm] at this
    · intro h k hk
      rw [cf_verschiebung]
      split_ifs
      · exact h _ ((Nat.div_lt_iff_lt_mul hm).2 (by omega))
      · rfl
  exists_verschiebung_smul_sub_mem m y hy := by
    refine ⟨lin (cf m y), ?_⟩
    rw [mem_vFiltration, mem_tFilt] at hy ⊢
    intro k hk
    rw [map_sub, cf_verschiebung_lin]
    by_cases hkm : k = (m : ℕ)
    · rw [if_pos hkm, hkm, sub_self]
    · rw [if_neg hkm, hy k (by omega), sub_self]
  exists_basis := by
    refine ⟨{tC}, fun x ↦ ⟨Finsupp.single ⟨tC, rfl⟩ (cf 1 x), ?_⟩, fun c hc ↦ ?_⟩
    · rw [Finsupp.sum_single_index (by rw [homothety_mem, lin_zero]), homothety_mem,
        mem_vFiltration, mem_tFilt]
      intro k hk
      rw [map_sub, cf_lin]
      interval_cases k
      · rw [cf_zero_left, if_neg zero_ne_one, sub_zero]
      · rw [if_pos rfl, sub_self]
    · rw [Finsupp.unique_single c, Finsupp.sum_single_index (by rw [homothety_mem, lin_zero]),
        homothety_mem, mem_vFiltration, mem_tFilt] at hc
      have h1 := hc 1 one_lt_two
      rw [cf_lin, if_pos rfl] at h1
      rw [Finsupp.unique_single c, h1, Finsupp.single_zero]

/-- The reduced `Cart(ℤ)`-module `𝒞(𝔾̂_a; ℤ)` of curves `γ(t) ∈ tℤ⟦t⟧` of the additive formal
group, `t`-adic topology, `V_n γ(t) = γ(tⁿ)`, `𝒞/𝒞² ≅ ℤ` free on the class of `t`.
See more: Hazewinkel, Formal Groups and Applications, Definition (26.1.7).
Catalogue: ht-def-reduced-cartier-module. -/
theorem isReduced_gaCurve_int : FGA.CartierRing.IsReduced.{0, 0, 0} ℤ (GaCurve ℤ) :=
  isReduced_gaCurve

end Reduced

end HT.Witnesses.RingTheory.FormalGroup.Cartier.Module
