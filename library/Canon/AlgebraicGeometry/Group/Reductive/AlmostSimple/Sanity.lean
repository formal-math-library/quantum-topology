import Canon.AlgebraicGeometry.Group.Reductive.AlmostSimple
import Canon.AlgebraicGeometry.Group.Reductive.Simple.Sanity
import Mathlib.LinearAlgebra.Complex.Module

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineGroupScheme
open AlgebraicGeometry.AffineGroupScheme.SimpleSanity

namespace AlgebraicGroup.AlmostSimpleSanity

variable {K : Type u} [Field K]

local notation "Ks" => SeparableClosure K

/-- A group functor whose groups of points are all commutative is its own centre. -/
theorem center_eq_top_of_comm {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    (h : ∀ (R : CommAlgCat.{u} k) (a b : G.obj R), a * b = b * a) (R : CommAlgCat.{u} k) :
    AlgebraicGroup.center G R = ⊤ :=
  eq_top_iff.2 fun _ _ => ⟨trivial, fun S _ x _ => h S _ x⟩

/-- A group functor with commutative groups of points is not almost simple (`G = Z`). -/
theorem not_isAlmostSimple_of_comm (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable]
    (h : ∀ (R : CommAlgCat.{u} K) (a b : G.obj R), a * b = b * a) : ¬ IsAlmostSimple G := by
  rintro ⟨-, -, ⟨R, hR⟩, -⟩
  exact hR (center_eq_top_of_comm G h R)

/-- Commutativity of the groups of points passes along an isomorphism of group functors. -/
theorem comm_of_iso {G H : CommAlgCat.{u} K ⥤ GrpCat.{u}} (e : G ≅ H)
    (h : ∀ (R : CommAlgCat.{u} K) (a b : H.obj R), a * b = b * a)
    (R : CommAlgCat.{u} K) (a b : G.obj R) : a * b = b * a := by
  apply (e.app R).groupIsoToMulEquiv.injective
  rw [map_mul, map_mul]
  exact h R _ _

/-- The trivial group `𝔾_m⁰` is not almost simple: `G/Z` is trivial, and the trivial group is not
simple. -/
theorem not_isAlmostSimple_splitTorus_zero : ¬ IsAlmostSimple (splitTorus K 0) :=
  not_isAlmostSimple_of_comm _ fun _ _ _ => funext fun i => i.elim0

/-- `𝔾_m` is not almost simple: it is commutative, so `G = Z`. -/
theorem not_isAlmostSimple_multiplicativeGroup : ¬ IsAlmostSimple (multiplicativeGroup K) :=
  not_isAlmostSimple_of_comm _ fun R a b => @mul_comm Rˣ _ a b

/-- `G × G` is not almost simple, for `G` smooth, connected and nontrivial: `G × 1` is a smooth
connected normal subgroup that is neither `1` nor `G × G`. -/
theorem not_isAlmostSimple_prodSelf (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] [(prodSelf G ⋙ forget GrpCat).IsCorepresentable]
    (hs : AffineGroupScheme.IsSmooth G) (hc : AffineGroupScheme.IsConnected G)
    (h : ∃ (R : CommAlgCat.{u} K) (a : G.obj R), a ≠ 1) : ¬ IsAlmostSimple (prodSelf G) := by
  obtain ⟨R, a, ha⟩ := h
  rintro ⟨-, -, -, h4⟩
  rcases h4 (inlProdSelfSubgroup G hs hc) with hbot | htop
  · have hx : ((a, 1) : G.obj R × G.obj R) ∈
        ((inlProdSelfSubgroup G hs hc).ι.app R).hom.range := ⟨a, rfl⟩
    rw [hbot R] at hx
    exact ha (congrArg Prod.fst (Subgroup.mem_bot.1 hx))
  · obtain ⟨x, hx⟩ : ((1, a) : G.obj R × G.obj R) ∈
        ((inlProdSelfSubgroup G hs hc).ι.app R).hom.range := htop R ▸ Subgroup.mem_top _
    exact ha (congrArg Prod.snd hx).symm

/-- A group functor with commutative groups of points is not geometrically almost simple. -/
theorem not_isGeometricallyAlmostSimple_of_comm (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable]
    (h : ∀ (R : CommAlgCat.{u} K) (a b : G.obj R), a * b = b * a) :
    ¬ IsGeometricallyAlmostSimple G :=
  not_isAlmostSimple_of_comm _ fun _ => h _

/-- `𝔾_m` is not geometrically almost simple: `(𝔾_m)_{K_s}` is commutative. -/
theorem not_isGeometricallyAlmostSimple_multiplicativeGroup :
    ¬ IsGeometricallyAlmostSimple (multiplicativeGroup K) :=
  not_isGeometricallyAlmostSimple_of_comm _ fun R a b => @mul_comm Rˣ _ a b

/-- `G × G` is not geometrically almost simple when `G_{K_s}` is smooth, connected and nontrivial:
`(G × G)_{K_s} = G_{K_s} × G_{K_s}` has the normal factor `G_{K_s} × 1`. -/
theorem not_isGeometricallyAlmostSimple_prodSelf (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] [(prodSelf G ⋙ forget GrpCat).IsCorepresentable]
    (hs : AffineGroupScheme.IsSmooth (AffineGroupScheme.restrictBase Ks G))
    (hc : AffineGroupScheme.IsConnected (AffineGroupScheme.restrictBase Ks G))
    (h : ∃ (R : CommAlgCat.{u} Ks) (a : (AffineGroupScheme.restrictBase Ks G).obj R), a ≠ 1) :
    ¬ IsGeometricallyAlmostSimple (prodSelf G) := by
  have : (prodSelf (AffineGroupScheme.restrictBase Ks G) ⋙ forget GrpCat).IsCorepresentable :=
    inferInstanceAs
      ((AffineGroupScheme.restrictBase Ks (prodSelf G)) ⋙ forget GrpCat).IsCorepresentable
  exact not_isAlmostSimple_prodSelf (AffineGroupScheme.restrictBase Ks G) hs hc h

/-- The class of a group functor with commutative groups of points is not in `S(k)`. -/
theorem class_not_mem_of_comm (H : CommAlgCat.{u} K ⥤ GrpCat.{u})
    (h : ∀ (R : CommAlgCat.{u} K) (a b : H.obj R), a * b = b * a) :
    Quotient.mk (isIsomorphicSetoid _) H ∉ splitSimplyConnectedAlmostSimpleClasses K := by
  rintro ⟨G, hG, _, -, hgas, -⟩
  obtain ⟨e⟩ := Quotient.exact hG
  exact not_isGeometricallyAlmostSimple_of_comm G (comm_of_iso e h) hgas

/-- The class of the trivial group is not in `S(k)`. -/
theorem trivial_class_not_mem :
    Quotient.mk (isIsomorphicSetoid _) (splitTorus K 0) ∉
      splitSimplyConnectedAlmostSimpleClasses K :=
  class_not_mem_of_comm _ fun _ _ _ => funext fun i => i.elim0

/-- The class of `𝔾_m` (split, but a torus) is not in `S(k)`. -/
theorem multiplicativeGroup_class_not_mem :
    Quotient.mk (isIsomorphicSetoid _) (multiplicativeGroup K) ∉
      splitSimplyConnectedAlmostSimpleClasses K :=
  class_not_mem_of_comm _ fun R a b => @mul_comm Rˣ _ a b

/-- The identity of a `K`-algebra is faithfully flat. -/
theorem faithfullyFlat_id (R : CommAlgCat.{u} K) : (𝟙 R : R ⟶ R).hom.toRingHom.FaithfullyFlat :=
  RingHom.FaithfullyFlat.of_bijective Function.bijective_id

/-- The identity of a `K`-algebra is of finite presentation. -/
theorem finitePresentation_id (R : CommAlgCat.{u} K) :
    (𝟙 R : R ⟶ R).hom.toRingHom.FinitePresentation :=
  RingHom.FinitePresentation.id R

/-- The first projection `A × B → A`. -/
def fstHom (A B : CommAlgCat.{u} K ⥤ GrpCat.{u}) : prod A B ⟶ A where
  app _ := GrpCat.ofHom (MonoidHom.fst _ _)

/-- The second projection `A × B → B`. -/
def sndHom (A B : CommAlgCat.{u} K ⥤ GrpCat.{u}) : prod A B ⟶ B where
  app _ := GrpCat.ofHom (MonoidHom.snd _ _)

/-- The trivial homomorphism `G → 1`. -/
def toTrivial (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) : G ⟶ splitTorus K 0 where
  app _ := GrpCat.ofHom 1
  naturality _ _ _ := by ext x; exact funext fun i => i.elim0

/-- `𝔾_m = (𝔾_m × 𝔾_m)/(1 × 𝔾_m)`: the first projection is a central quotient, with a
positive-dimensional kernel. -/
theorem isCentralQuotient_fst_multiplicativeGroup :
    IsCentralQuotient (fstHom (multiplicativeGroup K) (multiplicativeGroup K)) := by
  refine ⟨fun R => ?_, fun R b =>
    ⟨R, 𝟙 R, faithfullyFlat_id R, finitePresentation_id R, (b, 1), ?_⟩⟩
  · rw [center_eq_top_of_comm _ (fun R a b => @mul_comm (Rˣ × Rˣ) _ a b) R]
    exact le_top
  · rw [CategoryTheory.Functor.map_id]
    rfl

/-- `SL_2 → 1` is not a central quotient: its kernel `SL_2` is not central. -/
theorem not_isCentralQuotient_specialLinear_toTrivial :
    ¬ IsCentralQuotient (toTrivial (specialLinear K 2)) := by
  rintro ⟨hker, -⟩
  let g : Matrix.SpecialLinearGroup (Fin 2) K := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let h : Matrix.SpecialLinearGroup (Fin 2) K := ⟨!![1, 0; -1, 1], by simp [Matrix.det_fin_two]⟩
  have hg : g ∈ ((toTrivial (specialLinear K 2)).app (CommAlgCat.of K K)).hom.ker :=
    MonoidHom.mem_ker.2 rfl
  obtain ⟨-, hc⟩ := hker _ hg
  have hcomm : g * h = h * g := hc (CommAlgCat.of K K) (𝟙 _) h trivial
  have h00 := congrArg (fun m : Matrix.SpecialLinearGroup (Fin 2) K =>
    (m : Matrix (Fin 2) (Fin 2) K) 0 0) hcomm
  change (!![1, 1; 0, 1] * !![1, 0; -1, 1] : Matrix (Fin 2) (Fin 2) K) 0 0 =
    (!![1, 0; -1, 1] * !![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) K) 0 0 at h00
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two] at h00
  simp at h00

/-- The presheaf `R ↦ (Rˣ)²` of squares over `ℝ`, that is, `R ↦ Rˣ / μ₂(R)`. -/
def squares : CommAlgCat.{0} ℝ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (powMonoidHom 2 : Rˣ →* Rˣ).range
  map {R S} φ := GrpCat.ofHom (((Units.map (φ.hom : R →* S)).comp (Subgroup.subtype _)).codRestrict
    _ (by rintro ⟨_, x, rfl⟩; exact ⟨Units.map (φ.hom : R →* S) x, by simp⟩))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Squaring, from `𝔾_m` onto the presheaf of squares. -/
def toSquares : multiplicativeGroup ℝ ⟶ squares where
  app R := GrpCat.ofHom (powMonoidHom 2 : Rˣ →* Rˣ).rangeRestrict
  naturality R S f := GrpCat.hom_ext (MonoidHom.ext fun x => Subtype.ext
    (map_pow (Units.map (f.hom : R →* S)) (x : Rˣ) 2).symm)

/-- The presheaf of squares is no affine group scheme: `-1` is a square over `ℂ` and is fixed by
complex conjugation, but it is no square over `ℝ`. -/
theorem not_isCorepresentable_squares : ¬ (squares ⋙ forget GrpCat).IsCorepresentable := by
  rintro ⟨A, ⟨e⟩⟩
  let c : CommAlgCat.of ℝ ℂ ⟶ CommAlgCat.of ℝ ℂ := CommAlgCat.ofHom Complex.conjAe.toAlgHom
  let m : (squares ⋙ forget GrpCat).obj (CommAlgCat.of ℝ ℂ) :=
    (⟨-1, Units.mk0 Complex.I Complex.I_ne_zero, by ext; simp⟩ : (powMonoidHom 2 : ℂˣ →* ℂˣ).range)
  let f := e.homEquiv.symm m
  have hf : f ≫ c = f := by
    apply e.homEquiv.injective
    rw [e.homEquiv_comp, Equiv.apply_symm_apply]
    refine Subtype.ext (Units.ext ?_)
    change (starRingEnd ℂ) (-1) = -1
    simp
  have hre (a) : ((f.hom a).re : ℂ) = f.hom a :=
    Complex.conj_eq_iff_re.mp (congrArg (fun g => g.hom a) hf)
  let g : A ⟶ CommAlgCat.of ℝ ℝ := CommAlgCat.ofHom
    { toFun a := (f.hom a).re
      map_one' := by simp
      map_zero' := by simp
      map_add' a b := by simp
      map_mul' a b := by
        apply Complex.ofReal_injective
        rw [Complex.ofReal_mul, hre, hre, hre, map_mul]
      commutes' r := by rw [AlgHom.commutes]; simp }
  have hg : g ≫ CommAlgCat.ofHom Complex.ofRealAm = f := by
    ext a
    exact hre a
  have h₁ := e.homEquiv_comp (CommAlgCat.ofHom Complex.ofRealAm) g
  rw [hg, Equiv.apply_symm_apply] at h₁
  let y : (powMonoidHom 2 : ℝˣ →* ℝˣ).range := e.homEquiv g
  obtain ⟨x, hx⟩ := y.2
  have h₂ : (-1 : ℂ) = (((y : ℝˣ) : ℝ) : ℂ) :=
    congrArg (fun z : (powMonoidHom 2 : ℂˣ →* ℂˣ).range => ((z : ℂˣ) : ℂ)) h₁
  have h₃ : (x : ℝ) ^ 2 = ((y : ℝˣ) : ℝ) := congrArg Units.val hx
  have h₄ : (-1 : ℝ) = ((y : ℝˣ) : ℝ) := by exact_mod_cast h₂
  nlinarith [sq_nonneg (x : ℝ)]

/-- The presheaf quotient `𝔾_m → 𝔾_m / μ₂` has a central kernel and is onto, but its target is no
affine group scheme. So it is no central quotient, and no presentation can end in it. -/
theorem toSquares_surjective_and_not_isCorepresentable :
    (∀ R, (toSquares.app R).hom.ker ≤ AlgebraicGroup.center (multiplicativeGroup ℝ) R) ∧
      (∀ R, Function.Surjective (toSquares.app R).hom) ∧
      ¬ (squares ⋙ forget GrpCat).IsCorepresentable := by
  refine ⟨fun R => ?_, fun R => (powMonoidHom 2 : Rˣ →* Rˣ).rangeRestrict_surjective,
    not_isCorepresentable_squares⟩
  rw [center_eq_top_of_comm (multiplicativeGroup ℝ) (fun R a b => @mul_comm Rˣ _ a b) R]
  exact le_top

/-- Every torus `T` over `K` has a six-step presentation: no almost simple factor, `S = 1`, and
`T = (1 × T)/1`. -/
theorem nonempty_sixStepPresentation_of_isTorus (T : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(T ⋙ forget GrpCat).IsCorepresentable] (hT : AffineGroupScheme.IsTorus T) :
    Nonempty (SixStepPresentation T) := by
  refine ⟨{
      n := 0
      L := fun i => i.elim0
      field := fun i => i.elim0
      algebra := fun i => i.elim0
      finiteDimensional := fun i => i.elim0
      isSeparable := fun i => i.elim0
      H := fun i => i.elim0
      corep := fun i => i.elim0
      isTwist := fun i => i.elim0
      S := splitTorus K 0
      corepS := inferInstance
      π₁ := toTrivial _
      isCentralQuotient_π₁ := ⟨fun R => ?_, fun R b =>
        ⟨R, 𝟙 R, faithfullyFlat_id R, finitePresentation_id R, 1, funext fun i => i.elim0⟩⟩
      T := T
      isTorus := hT
      π₂ := sndHom _ _
      isCentralQuotient_π₂ := ⟨fun R x hx => ⟨trivial, fun S f y _ => ?_⟩, fun R b =>
        ⟨R, 𝟙 R, faithfullyFlat_id R, finitePresentation_id R, (1, b), ?_⟩⟩ }⟩
  · rw [center_eq_top_of_comm _ (fun _ _ _ => funext fun i => i.elim0) R]
    exact le_top
  · obtain ⟨s, t⟩ := x
    obtain ⟨y₁, y₂⟩ := y
    have ht : t = 1 := MonoidHom.mem_ker.1 hx
    subst ht
    refine Prod.ext (funext fun i => i.elim0) ?_
    change (T.map f).hom 1 * y₂ = y₂ * (T.map f).hom 1
    rw [map_one, one_mul, mul_one]
  · rw [CategoryTheory.Functor.map_id]
    rfl

/-- `𝔾_m = 𝔾_m^1` over `ℚ` is a torus: `(𝔾_m^1)_{ℚ^s} = 𝔾_m^1` on the nose. -/
theorem isTorus_splitTorus_rat_one : AffineGroupScheme.IsTorus (splitTorus ℚ 1) :=
  ⟨1, ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)⟩⟩

/-- Degenerate witness: the six-step presentation of `𝔾_m` over `ℚ` with no almost simple factor
(`n = 0`, `S = 1`, `𝔾_m = (1 × 𝔾_m)/1`). Steps 1–5 hold vacuously; it clears nothing. -/
def sixStepGmRat : SixStepPresentation (splitTorus ℚ 1) :=
  Classical.choice (nonempty_sixStepPresentation_of_isTorus _ isTorus_splitTorus_rat_one)

end AlgebraicGroup.AlmostSimpleSanity

end
