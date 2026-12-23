import Canon.DerivedGeometry.DG.ModuleTensor

/-!
# Base change of maps of semifree dg modules, and associativity of composition

A map of degree `n` between semifree modules over `A` is determined by its values on the
generators, so it has a base change along a map `A → B` of dg algebras, and base change commutes
with the differential of maps.

## Main definitions

* `DerivedGeometry.SemifreeModule.homBaseChange φ f`.
-/

universe u v

open CategoryTheory DerivedGeometry.DGModule

namespace DerivedGeometry

variable {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k}

namespace DGModule

variable {M N P Q : DGModule A}

/-- A map of degree `n` takes any scalar out with the sign operator. -/
lemma map_smul_twist {n : ℤ} {f : M.carrier →+ N.carrier} (hf : f ∈ gradedHom M N n)
    (a : A.carrier) (x : M.carrier) : f (a • x) = Twist.twistPow A n a • f x := by
  induction a using DirectSum.Decomposition.inductionOn A.deg with
  | zero => simp
  | add a b ha hb => simp [add_smul, ha, hb]
  | @homogeneous e a => rw [hf.2 a.2, Twist.twistPow_apply n a.2, smul_assoc]

/-- Composition of classes of maps is associative. -/
lemma homComp_assoc {a b c ab bc abc : ℤ} (hab : a + b = ab) (hbc : b + c = bc)
    (h : ab + c = abc) (h' : a + bc = abc) (x : homHomology P Q c) (y : homHomology N P b)
    (z : homHomology M N a) :
    homComp h x (homComp hab y z) = homComp h' (homComp hbc x y) z := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    induction y using QuotientAddGroup.induction_on with
    | H y =>
      induction z using QuotientAddGroup.induction_on with
      | H z => exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl))

end DGModule

namespace SemifreeModule

variable {F G : SemifreeModule A}

lemma twistPow_map (φ : A ⟶ B) (n : ℤ) (a : A.carrier) :
    φ.toAlgHom (Twist.twistPow A n a) = Twist.twistPow B n (φ.toAlgHom a) := by
  induction a using DirectSum.Decomposition.inductionOn A.deg with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | @homogeneous e a =>
    rw [Twist.twistPow_apply n a.2, Twist.twistPow_apply n (φ.map_mem a.2), map_zsmul]

/-- The base change of an additive map out of a semifree module, read on the generators, as a map
that takes scalars out with the sign of a map of degree `n`. -/
noncomputable def homBaseChange (φ : A ⟶ B) (n : ℤ)
    (f : (F.basis →₀ A.carrier) →+ (G.basis →₀ A.carrier)) :
    (F.basis →₀ B.carrier) →+ (G.basis →₀ B.carrier) :=
  Finsupp.liftAddHom fun i : F.basis => AddMonoidHom.mk'
    (fun c => Twist.twistPow B n c • G.toBaseChange φ (f (Finsupp.single i 1)))
    fun c c' => by rw [map_add, add_smul]

variable {φ : A ⟶ B} {n : ℤ} {f : (F.basis →₀ A.carrier) →+ (G.basis →₀ A.carrier)}

lemma homBaseChange_single (i : F.basis) (c : B.carrier) :
    homBaseChange φ n f (Finsupp.single i c) =
      Twist.twistPow B n c • G.toBaseChange φ (f (Finsupp.single i 1)) :=
  Finsupp.liftAddHom_apply_single _ i c

lemma homBaseChange_toBaseChange (hf : f ∈ gradedHom F.toDGModule G.toDGModule n)
    (x : F.basis →₀ A.carrier) :
    homBaseChange φ n f (F.toBaseChange φ x) = G.toBaseChange φ (f x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i c =>
    have h1 : F.toBaseChange φ (Finsupp.single i c) = Finsupp.single i (φ.toAlgHom c) :=
      Finsupp.mapRange_single (hf := map_zero φ.toAlgHom) ..
    have h2 : (Finsupp.single i c : F.basis →₀ A.carrier) = c • Finsupp.single i 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have h3 : f (Finsupp.single i c) = Twist.twistPow A n c • f (Finsupp.single i 1) :=
      (congrArg f h2).trans (map_smul_twist (M := F.toDGModule) (N := G.toDGModule) hf c _)
    rw [h1, homBaseChange_single, h3, toBaseChange_smul, twistPow_map]

lemma homBaseChange_mem (hf : f ∈ gradedHom F.toDGModule G.toDGModule n) :
    homBaseChange φ n f ∈ gradedHom (F.baseChange φ).toDGModule (G.baseChange φ).toDGModule n := by
  refine ⟨fun {m} (x : F.basis →₀ B.carrier) hx => ?_,
    fun {e a} ha (x : F.basis →₀ B.carrier) => ?_⟩
  · let T : (F.basis →₀ B.carrier) →+ (G.basis →₀ B.carrier) := homBaseChange φ n f
    change T x ∈ (G.baseChange φ).degSubgroup (m + n)
    rw [← x.sum_single, Finsupp.sum, map_sum]
    refine sum_mem fun i _ => ?_
    simp only [T]
    rw [homBaseChange_single]
    have h := (G.baseChange φ).toDGModule.smul_mem (Twist.twistPow_mem n (hx i))
      (G.toBaseChange_mem φ (hf.1 (F.single_mem (i := i) SetLike.GradedOne.one_mem (zero_add _))))
    have e : m - (F.baseChange φ).degree i + (F.degree i + n) = m + n := by
      change m - F.degree i + (F.degree i + n) = m + n
      ring
    exact e ▸ h
  · let T : (F.basis →₀ B.carrier) →+ (G.basis →₀ B.carrier) := homBaseChange φ n f
    change T (a • x) = ((n * e).negOnePow : ℤ) • (a • T x : G.basis →₀ B.carrier)
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | single i c =>
      simp only [T]
      rw [Finsupp.smul_single, homBaseChange_single, homBaseChange_single, smul_eq_mul,
        Twist.twistPow_mul, Twist.twistPow_apply n ha, mul_smul, smul_assoc]

/-- Maps of one degree out of a base change agree as soon as they agree on the generators. -/
lemma hom_ext_gen {N : DGModule B} {g g' : (F.baseChange φ).toDGModule.carrier →+ N.carrier}
    (hg : g ∈ gradedHom _ _ n) (hg' : g' ∈ gradedHom _ _ n)
    (h : ∀ i : F.basis, g (F.toBaseChange φ (Finsupp.single i 1)) =
      g' (F.toBaseChange φ (Finsupp.single i 1))) : g = g' := by
  let u : (F.basis →₀ B.carrier) →+ N.carrier := g
  let u' : (F.basis →₀ B.carrier) →+ N.carrier := g'
  suffices u = u' from this
  refine Finsupp.addHom_ext fun i c => ?_
  have e : (Finsupp.single i c : F.basis →₀ B.carrier) =
      c • F.toBaseChange φ (Finsupp.single i 1) := by
    rw [show F.toBaseChange φ (Finsupp.single i 1) = Finsupp.single i (φ.toAlgHom 1) from
      Finsupp.mapRange_single (hf := map_zero φ.toAlgHom) .., map_one, Finsupp.smul_single,
      smul_eq_mul, mul_one]
  exact (congrArg g e).trans ((map_smul_twist hg c _).trans ((congrArg _ (h i)).trans
    ((map_smul_twist hg' c _).symm.trans (congrArg g' e).symm)))

lemma homD_homBaseChange (hf : f ∈ gradedHom F.toDGModule G.toDGModule n) :
    homD (F.baseChange φ).toDGModule (G.baseChange φ).toDGModule n
        (homBaseChange (F := F) (G := G) φ n f) =
      homBaseChange (F := F) (G := G) φ (n - 1) (homD F.toDGModule G.toDGModule n f) := by
  have hDf : homD F.toDGModule G.toDGModule n f ∈ gradedHom F.toDGModule G.toDGModule (n - 1) :=
    homD_mem _ _ hf
  refine hom_ext_gen (φ := φ) (homD_mem _ _ (homBaseChange_mem hf))
    (homBaseChange_mem (F := F) (G := G) hDf)
    fun i => ?_
  let x : F.basis →₀ A.carrier := Finsupp.single i 1
  let T : (F.basis →₀ B.carrier) →+ (G.basis →₀ B.carrier) := homBaseChange φ n f
  let dA : (F.basis →₀ A.carrier) →+ (F.basis →₀ A.carrier) := extendD A F.differential
  let dG : (G.basis →₀ A.carrier) →+ (G.basis →₀ A.carrier) := extendD A G.differential
  let dB : (F.basis →₀ B.carrier) →+ (F.basis →₀ B.carrier) :=
    extendD B (F.baseChange φ).differential
  let dGB : (G.basis →₀ B.carrier) →+ (G.basis →₀ B.carrier) :=
    extendD B (G.baseChange φ).differential
  refine Eq.trans ?_ (homBaseChange_toBaseChange (F := F) (G := G) (φ := φ) hDf x).symm
  change dGB (T (F.toBaseChange φ x)) - (n.negOnePow : ℤ) • T (dB (F.toBaseChange φ x)) =
    G.toBaseChange φ (dG (f x) - (n.negOnePow : ℤ) • f (dA x))
  have h3 : dB (F.toBaseChange φ x) = F.toBaseChange φ (dA x) := (F.toBaseChange_d φ x).symm
  rw [h3, map_sub, map_zsmul]
  refine congrArg₂ (fun (p q : G.basis →₀ B.carrier) => p - (n.negOnePow : ℤ) • q) ?_
    (homBaseChange_toBaseChange hf _)
  exact (congrArg dGB (homBaseChange_toBaseChange hf x)).trans (G.toBaseChange_d φ (f x)).symm

end SemifreeModule

end DerivedGeometry
