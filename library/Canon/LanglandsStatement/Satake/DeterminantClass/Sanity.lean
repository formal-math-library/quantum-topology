/-
Tests for the determinant line and its class.
-/
import Canon.LanglandsStatement.Satake.DeterminantClass
import Canon.Lemmas.LanglandsSatake.DeterminantLineLevels
import Canon.Lemmas.LanglandsSatake.DeterminantLinePoint
import Canon.Lemmas.LanglandsSatake.Fibre.SumClass
import Canon.Lemmas.LanglandsStatement.GLTwoSchubertBoundary
import Canon.Lemmas.LanglandsStatement.Satake.DeterminantClassNonzero
import Canon.Lemmas.LanglandsStatement.Satake.FrameChartPoints
import Canon.Lemmas.LinearAlgebra.ExteriorPower.QuotientMinor
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the determinant line and its class

The line:
* The Plücker coordinates are global sections, each a frame on its chart. Their values at a subspace
  are the maximal minors of a basis.
* A change of basis of the subspace multiplies the values of the sections by its determinant, so the
  fibre at a subspace `V` of `k^m` is `det(k^m / V)`; at the lattice `L` of a loop it is
  `det(t⁻ᴺ Λ₀ / L)`.
* The lines are very ample: the values of the sections, up to a common factor, determine the point.
* The coordinates of a level restrict to those of the previous one.
* For `GL₂` the lattices of the loops `[[1, c t⁻¹], [0, 1]]` and their limit form a projective line
  in the affine Grassmannian, on which the line has degree one.
* For the multiplicative group the line of level one has no global frame.

The class:
* It is minus the class of the determinant line.
* It is zero at level zero, not zero at level one of the multiplicative group, and there it differs
  from the class of the determinant line, which fixes its sign.
* The class of a level restricts to that of the previous one.
* For `GL₂` it restricts to the class of the multiplicative group on that projective line.
-/

noncomputable section

namespace LanglandsStatement.Satake.DeterminantClassTests

universe w w' u

open AlgebraicGeometry CategoryTheory ClassicalLanglands LanglandsSatake

attribute [local instance] MatrixRealisation.isOpenImmersion_factorInjection

section Coordinates

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (j : Fin ρ.count) (N : ℕ)

/-- The quotient `p_c / p_a` of two Plücker coordinates on the chart of `a`; it is zero if they are
coordinates of subspaces of different dimensions. -/
def coordinateQuotient (a c : ρ.ChartIndex j N) :
    Γ((ρ.latticeAmbient N k).left, ρ.ambientChart j N a) :=
  if h : a.1 = c.1 then
    pullFun (ρ.factorProjection j N) (ρ.factorInjection j N a.1.down) _
      (pluckerRatio k (ρ.Slots j N) a.1.down a.2 (h ▸ c.2))
  else 0

/-- There are no functions but zero where two charts of different dimensions meet. -/
theorem subsingleton_of_chart {a b : ρ.ChartIndex j N} (h : a.1 ≠ b.1)
    {T : (ρ.latticeAmbient N k).left.Opens} (ha : T ≤ ρ.ambientChart j N a)
    (hb : T ≤ ρ.ambientChart j N b) : Subsingleton Γ((ρ.latticeAmbient N k).left, T) := by
  have hT := ρ.le_bot_of_chart j N h ha hb
  rw [le_bot_iff] at hT
  subst hT
  exact CommRingCat.subsingleton_of_isTerminal
    ((ρ.latticeAmbient N k).left.sheaf.isTerminalOfEmpty)

/-- Where two charts meet, the quotient of their coordinates is the cocycle. -/
theorem restrictFun_coordinateQuotient {a b : ρ.ChartIndex j N}
    {T : (ρ.latticeAmbient N k).left.Opens} (ha : T ≤ ρ.ambientChart j N a)
    (hb : T ≤ ρ.ambientChart j N b) : restrictFun ha (coordinateQuotient ρ j N a b) =
      restrictFun (le_inf ha hb) (ρ.determinantCocycle j N a b) := by
  by_cases h : a.1 = b.1
  · rw [coordinateQuotient, MatrixRealisation.determinantCocycle, dif_pos h]
    exact (congrArg _ (dif_pos h)).trans (restrictFun_restrictFun _ _ _).symm
  · have := subsingleton_of_chart ρ j N h ha hb
    exact Subsingleton.elim _ _

/-- Where two charts meet, the quotients of one coordinate differ by the quotient of theirs. -/
theorem coordinateQuotient_mul (a b c : ρ.ChartIndex j N)
    (T : (ρ.latticeAmbient N k).left.Opens) (ha : T ≤ ρ.ambientChart j N a)
    (hb : T ≤ ρ.ambientChart j N b) :
    restrictFun hb (coordinateQuotient ρ j N b c) =
      restrictFun hb (coordinateQuotient ρ j N b a) *
        restrictFun ha (coordinateQuotient ρ j N a c) := by
  by_cases hab : b.1 = a.1
  swap
  · have := subsingleton_of_chart ρ j N hab hb ha
    exact Subsingleton.elim _ _
  obtain ⟨d, J⟩ := b
  obtain ⟨d', J'⟩ := a
  obtain ⟨d'', J''⟩ := c
  obtain rfl : d = d' := hab
  by_cases hac : d = d''
  swap
  · have h0 : ∀ J, coordinateQuotient ρ j N ⟨d, J⟩ ⟨d'', J''⟩ = 0 := fun J => dif_neg hac
    rw [h0, h0, map_zero, map_zero, mul_zero]
  obtain rfl := hac
  have h1 : ∀ J J', coordinateQuotient ρ j N ⟨d, J⟩ ⟨d, J'⟩ = pullFun (ρ.factorProjection j N)
      (ρ.factorInjection j N d.down) _ (pluckerRatio k (ρ.Slots j N) d.down J J') := fun J J' =>
    dif_pos rfl
  rw [h1, h1, h1]
  let π := ρ.factorProjection j N
  let e := ρ.factorInjection j N d.down
  let D := pluckerChart k (ρ.Slots j N) d.down J ⊓ pluckerChart k (ρ.Slots j N) d.down J'
  have hT : T ≤ π ⁻¹ᵁ (e ''ᵁ D) := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hb hx
    obtain ⟨z, hz, hzx⟩ := ha hx
    obtain rfl : y = z := e.isOpenEmbedding.injective (hyx.trans hzx.symm)
    exact ⟨y, ⟨hy, hz⟩, hyx⟩
  have key := congrArg (fun s => restrictFun hT (pullFun π e D s))
    (pluckerRatio_mul k (ρ.Slots j N) d.down J J' J'' D inf_le_left inf_le_right)
  simp only [map_mul, pullFun_restrictFun, restrictFun_restrictFun] at key
  exact key.trans (mul_comm _ _)

/-- A Plücker coordinate as a global section of the determinant line: on each chart it is the
quotient by the coordinate of the chart. -/
def coordinateSection (c : ρ.ChartIndex j N) : Γ(ρ.determinantLine j N, ⊤) :=
  (⟨fun a => restrictFun inf_le_right (coordinateQuotient ρ j N a c), fun a b T _ ha hb => by
    simp only [restrictFun_restrictFun]
    rw [coordinateQuotient_mul ρ j N a b c T ha hb, restrictFun_coordinateQuotient ρ j N hb ha]⟩ :
    cocycleSections (ρ.ambientChart j N) (fun a b =>
      restrictFun (le_inf inf_le_right inf_le_left) (ρ.determinantCocycle j N b a)) ⊤)

/-- The restriction of a global section to a chart. -/
def onChart (a : ρ.ChartIndex j N) (s : Γ(ρ.determinantLine j N, ⊤)) :
    Γ(ρ.determinantLine j N, ρ.ambientChart j N a) :=
  (ρ.determinantLine j N).presheaf.map (homOfLE le_top).op s

/-- **The determinant line is the line `O(1)` of the Plücker coordinates**: each coordinate `p_a` is
a global section, a frame on its chart, and there `p_c` is its multiple by `p_c / p_a`. -/
theorem exists_coordinates : ∃ σ : ρ.ChartIndex j N → Γ(ρ.determinantLine j N, ⊤), ∀ a,
    IsFrame (ρ.determinantLine j N) (onChart ρ j N a (σ a)) ∧
      ∀ c, onChart ρ j N a (σ c) = coordinateQuotient ρ j N a c • onChart ρ j N a (σ a) := by
  let g : ∀ a b, Γ((ρ.latticeAmbient N k).left, ρ.ambientChart j N a ⊓ ρ.ambientChart j N b) :=
    fun a b => restrictFun (le_inf inf_le_right inf_le_left) (ρ.determinantCocycle j N b a)
  have hmul : ∀ (a b c : ρ.ChartIndex j N) (T : (ρ.latticeAmbient N k).left.Opens)
      (ha : T ≤ ρ.ambientChart j N a) (hb : T ≤ ρ.ambientChart j N b)
      (hc : T ≤ ρ.ambientChart j N c), restrictFun (le_inf ha hc) (g a c) =
        restrictFun (le_inf hb hc) (g b c) * restrictFun (le_inf ha hb) (g a b) := by
    intro a b c T ha hb hc
    simp only [g, restrictFun_restrictFun]
    exact (ρ.determinantCocycle_mul j N c b a T hc hb ha).trans (mul_comm _ _)
  refine ⟨coordinateSection ρ j N, fun a => ?_⟩
  have hV : ∀ b, ρ.ambientChart j N a ⊓ ρ.ambientChart j N b ≤ ⊤ ⊓ ρ.ambientChart j N b :=
    fun b => inf_le_inf_right _ le_top
  refine ⟨?_, fun c => Subtype.ext (funext fun b => ?_)⟩
  · have key := isFrame_cocycleFrame (X := ρ.latticeAmbient N k) (g := g)
      (fun a => by simp only [g, ρ.determinantCocycle_self, map_one]) hmul a
    refine (congrArg (IsFrame (ρ.determinantLine j N)) (Subtype.ext (funext fun b => ?_))).mp key
    change restrictFun _ (ρ.determinantCocycle j N b a) =
      restrictFun (hV b) (restrictFun inf_le_right (coordinateQuotient ρ j N b a))
    rw [restrictFun_restrictFun, restrictFun_coordinateQuotient ρ j N inf_le_right inf_le_left]
  · change restrictFun (hV b) (restrictFun inf_le_right (coordinateQuotient ρ j N b c)) =
      restrictFun inf_le_left (coordinateQuotient ρ j N a c) *
        restrictFun (hV b) (restrictFun inf_le_right (coordinateQuotient ρ j N b a))
    rw [restrictFun_restrictFun, restrictFun_restrictFun,
      coordinateQuotient_mul ρ j N a b c _ inf_le_left inf_le_right, mul_comm]

end Coordinates

section Values

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A subspace of each factor with a basis, with values in an algebra: the rows of a matrix with an
invertible minor. -/
structure SubspaceFrame (ρ : MatrixRealisation k H) (N : ℕ) (R : Type u) [CommRing R] where
  /-- The dimensions of the subspaces. -/
  dim : ρ.AmbientDim N
  /-- The matrices of the bases. -/
  rows : ∀ i, Matrix (Fin (dim i)) (ρ.Slots i N) R
  /-- The columns of a minor. -/
  columns : ∀ i, Fin (dim i) → ρ.Slots i N
  isUnit_det : ∀ i, IsUnit ((rows i).submatrix id (columns i)).det

variable {ρ : MatrixRealisation k H} {N : ℕ} {R : Type u} [CommRing R] [Algebra k R]

/-- The value of a global section of the determinant line at a point, read on a chart. -/
def pointValue {j : Fin ρ.count} (s : Γ(ρ.determinantLine j N, ⊤)) (c : ρ.ChartIndex j N)
    (p : Spec (CommRingCat.of R) ⟶ (ρ.latticeAmbient N k).left)
    (hp : ⊤ ≤ p ⁻¹ᵁ ρ.ambientChart j N c) : R :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).hom
    (p.appLE (⊤ ⊓ ρ.ambientChart j N c) ⊤ (le_inf le_top hp)
      ((s : cocycleSections (ρ.ambientChart j N) (fun a b =>
        restrictFun (le_inf inf_le_right inf_le_left) (ρ.determinantCocycle j N b a)) ⊤).1 c))

omit [Algebra k R] in
/-- The value depends on the point alone. -/
theorem pointValue_congr {j : Fin ρ.count} (s : Γ(ρ.determinantLine j N, ⊤))
    (c : ρ.ChartIndex j N) {p q : Spec (CommRingCat.of R) ⟶ (ρ.latticeAmbient N k).left}
    (e : p = q) (hp : ⊤ ≤ p ⁻¹ᵁ ρ.ambientChart j N c) (hq : ⊤ ≤ q ⁻¹ᵁ ρ.ambientChart j N c) :
    pointValue s c p hp = pointValue s c q hq := by
  subst e
  rfl

omit [Algebra k R] in
/-- The value is natural in the point. -/
theorem pointValue_comp {j : Fin ρ.count} (s : Γ(ρ.determinantLine j N, ⊤))
    (c : ρ.ChartIndex j N) (p : Spec (CommRingCat.of R) ⟶ (ρ.latticeAmbient N k).left)
    (hp : ⊤ ≤ p ⁻¹ᵁ ρ.ambientChart j N c) {S : Type u} [CommRing S] (f : R →+* S)
    (hq : ⊤ ≤ (Spec.map (CommRingCat.ofHom f) ≫ p) ⁻¹ᵁ ρ.ambientChart j N c) :
    pointValue s c (Spec.map (CommRingCat.ofHom f) ≫ p) hq = f (pointValue s c p hp) := by
  have key : (Spec.map (CommRingCat.ofHom f) ≫ p).appLE (⊤ ⊓ ρ.ambientChart j N c) ⊤
        (le_inf le_top hq) ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom =
      p.appLE (⊤ ⊓ ρ.ambientChart j N c) ⊤ (le_inf le_top hp) ≫
        (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ CommRingCat.ofHom f := by
    rw [← Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom f)) p
      (⊤ ⊓ ρ.ambientChart j N c) ⊤ ⊤ (le_inf le_top hp) le_top, Category.assoc]
    congr 1
    simp only [Scheme.Hom.appLE, Category.assoc]
    erw [Category.id_comp, Scheme.ΓSpecIso_naturality]
  exact congrArg (fun m => m.hom ((s : cocycleSections (ρ.ambientChart j N) (fun a b =>
    restrictFun (le_inf inf_le_right inf_le_left) (ρ.determinantCocycle j N b a)) ⊤).1 c)) key

namespace SubspaceFrame

variable (B : SubspaceFrame ρ N R) (j : Fin ρ.count)

/-- The point of the ambient. -/
abbrev point : Spec (CommRingCat.of R) ⟶ (ρ.latticeAmbient N k).left :=
  ρ.ambientPoint (K := k) N B.rows B.columns B.isUnit_det

/-- A maximal minor of the basis. -/
abbrev minor (J : Fin (B.dim j) → ρ.Slots j N) : R := ((B.rows j).submatrix id J).det

variable {j}

/-- The **value of a global section** of the determinant line at the subspaces, as a number: on a
chart a section is a quotient by a minor of the basis, so it is multiplied by this minor. -/
def value (s : Γ(ρ.determinantLine j N, ⊤)) : R :=
  pointValue s ⟨ULift.up (B.dim j), B.columns j⟩ B.point
    (ambientPoint_le_ambientChart ρ j N _ _ _ (B.isUnit_det j)) * B.minor j (B.columns j)

/-- **Every chart gives the same value**: the functions that give a section transform inversely to
the minors. -/
theorem pointValue_mul_minor (s : Γ(ρ.determinantLine j N, ⊤)) (J : Fin (B.dim j) → ρ.Slots j N)
    (hJ : IsUnit (B.minor j J)) :
    pointValue s ⟨ULift.up (B.dim j), J⟩ B.point
      (ambientPoint_le_ambientChart ρ j N _ _ _ hJ) * B.minor j J = B.value s := by
  let a : ρ.ChartIndex j N := ⟨ULift.up (B.dim j), B.columns j⟩
  let b : ρ.ChartIndex j N := ⟨ULift.up (B.dim j), J⟩
  let p := B.point
  let T := ρ.ambientChart j N a ⊓ ρ.ambientChart j N b
  have ha := ambientPoint_le_ambientChart ρ j N B.rows B.columns B.isUnit_det (B.isUnit_det j)
  have hb := ambientPoint_le_ambientChart ρ j N B.rows B.columns B.isUnit_det hJ
  have hT : ⊤ ≤ p ⁻¹ᵁ T := le_inf ha hb
  let s' : cocycleSections (ρ.ambientChart j N) (fun a b =>
      restrictFun (le_inf inf_le_right inf_le_left) (ρ.determinantCocycle j N b a)) ⊤ := s
  have e := congrArg (fun x => (Scheme.ΓSpecIso (CommRingCat.of R)).hom (p.appLE T ⊤ hT x))
    (s'.2 a b T le_top inf_le_left inf_le_right)
  simp only [map_mul, restrictFun_restrictFun] at e
  have hc := ambientPoint_appLE_determinantCocycle ρ j N B.rows B.columns B.isUnit_det J
    (B.columns j) hJ (le_inf hb ha)
  have e' : pointValue s b p hb = B.minor j (B.columns j) * Ring.inverse (B.minor j J) *
      pointValue s a p ha := by
    rw [← hc]
    simpa only [restrictFun, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE, pointValue] using e
  refine (congrArg (· * B.minor j J) e').trans ?_
  rw [mul_right_comm, mul_assoc (B.minor j (B.columns j)), Ring.inverse_mul_cancel _ hJ,
    mul_one, mul_comm]
  rfl

/-- **The Plücker coordinates have the minors as values.** -/
theorem value_coordinateSection (J : Fin (B.dim j) → ρ.Slots j N) :
    B.value (coordinateSection ρ j N ⟨ULift.up (B.dim j), J⟩) = B.minor j J := by
  let p := B.point
  let q := Grassmannian.chartPoint (k := k) (B.rows j) (B.columns j) (B.isUnit_det j)
  have hpq : p ≫ ρ.factorProjection j N = q ≫ ρ.factorInjection j N (B.dim j) :=
    ρ.ambientPoint_factor N B.rows B.columns B.isUnit_det j
  have hq : ⊤ ≤ q ⁻¹ᵁ pluckerChart k (ρ.Slots j N) (B.dim j) (B.columns j) := by
    rw [pluckerChart, Grassmannian.chartPoint_preimage_basicOpen]
    intro x _ hx
    exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx (B.isUnit_det j))
  have e : pointValue (coordinateSection ρ j N ⟨ULift.up (B.dim j), J⟩)
      ⟨ULift.up (B.dim j), B.columns j⟩ p
        (ambientPoint_le_ambientChart ρ j N _ _ _ (B.isUnit_det j)) =
      B.minor j J * Ring.inverse (B.minor j (B.columns j)) := by
    rw [← chartPoint_appLE_pluckerRatio (k := k) (B.rows j) (B.isUnit_det j) J hq,
      ← appLE_pullFun (ρ.factorProjection j N) (ρ.factorInjection j N (B.dim j)) p q hpq _
        (ambientPoint_le_ambientChart ρ j N B.rows B.columns B.isUnit_det (B.isUnit_det j)) hq]
    refine congrArg (Scheme.ΓSpecIso (CommRingCat.of R)).hom ?_
    refine (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.Hom.map_appLE p _ (homOfLE inf_le_right).op)) _).trans (congrArg _ ?_)
    exact dif_pos rfl
  rw [value, e, mul_assoc, Ring.inverse_mul_cancel _ (B.isUnit_det j), mul_one]

/-- A coordinate of another dimension has the value zero. -/
theorem value_coordinateSection_of_ne (c : ρ.ChartIndex j N) (h : B.dim j ≠ c.1.down) :
    B.value (coordinateSection ρ j N c) = 0 := by
  have h0 : coordinateQuotient ρ j N ⟨ULift.up (B.dim j), B.columns j⟩ c = 0 :=
    dif_neg fun e => h (congrArg ULift.down e)
  simp only [value, pointValue, coordinateSection, h0, map_zero, zero_mul]

/-- The value at the point of two bases is the same up to the quotient of two minors. -/
theorem value_mul_minor {M : ∀ i, Matrix (Fin (B.dim i)) (ρ.Slots i N) R}
    {I : ∀ i, Fin (B.dim i) → ρ.Slots i N} (h : ∀ i, IsUnit ((M i).submatrix id (I i)).det)
    (e : B.point = ρ.ambientPoint N M I h) (hj : IsUnit (B.minor j (I j)))
    (s : Γ(ρ.determinantLine j N, ⊤)) :
    SubspaceFrame.value ⟨B.dim, M, I, h⟩ s * B.minor j (I j) =
      B.value s * ((M j).submatrix id (I j)).det := by
  rw [← B.pointValue_mul_minor s (I j) hj, value, mul_right_comm]
  exact congrArg (· * _ * _) (pointValue_congr s _ e.symm _ _)

/-- The value does not depend on the choice of the columns. -/
theorem value_columns {I : ∀ i, Fin (B.dim i) → ρ.Slots i N}
    (h : ∀ i, IsUnit (B.minor i (I i))) (s : Γ(ρ.determinantLine j N, ⊤)) :
    SubspaceFrame.value ⟨B.dim, B.rows, I, h⟩ s = B.value s := by
  refine (h j).mul_right_cancel (B.value_mul_minor h ?_ (h j) s)
  refine ρ.ambient_hom_ext N ?_ fun i => ?_
  · rw [MatrixRealisation.ambientPoint_hom, MatrixRealisation.ambientPoint_hom]
  rw [MatrixRealisation.ambientPoint_factor, MatrixRealisation.ambientPoint_factor]
  exact congrArg (· ≫ _) (Grassmannian.point_eq_point (B.rows i) _ _ _ _ _ _)

/-- Another basis of the same subspaces. -/
def changeBasis (g : ∀ i, Matrix (Fin (B.dim i)) (Fin (B.dim i)) R) (hg : ∀ i, IsUnit (g i).det) :
    SubspaceFrame ρ N R where
  dim := B.dim
  rows i := g i * B.rows i
  columns := B.columns
  isUnit_det i := by
    rw [Matrix.submatrix_mul _ _ id id _ Function.bijective_id, Matrix.submatrix_id_id,
      Matrix.det_mul]
    exact (hg i).mul (B.isUnit_det i)

/-- **A change of basis of the subspace multiplies the values by its determinant.** -/
theorem value_changeBasis (g : ∀ i, Matrix (Fin (B.dim i)) (Fin (B.dim i)) R)
    (hg : ∀ i, IsUnit (g i).det) (s : Γ(ρ.determinantLine j N, ⊤)) :
    (B.changeBasis g hg).value s = (g j).det * B.value s := by
  have h : ∀ i, IsUnit ((g i * B.rows i).submatrix id (B.columns i)).det :=
    (B.changeBasis g hg).isUnit_det
  refine (B.isUnit_det j).mul_right_cancel ((B.value_mul_minor h ?_ (B.isUnit_det j) s).trans ?_)
  · refine ρ.ambient_hom_ext N ?_ fun i => ?_
    · rw [MatrixRealisation.ambientPoint_hom, MatrixRealisation.ambientPoint_hom]
    rw [MatrixRealisation.ambientPoint_factor, MatrixRealisation.ambientPoint_factor]
    exact congrArg (· ≫ _)
      (Grassmannian.chartPoint_mul (k := k) (B.rows i) (hg i) (B.columns i) _ (h i)).symm
  · rw [Matrix.submatrix_mul _ _ id id _ Function.bijective_id, Matrix.submatrix_id_id,
      Matrix.det_mul]
    ring

/-- The image under a homomorphism of algebras. -/
def map {S : Type u} [CommRing S] [Algebra k S] (f : R →ₐ[k] S) : SubspaceFrame ρ N S where
  dim := B.dim
  rows i := (B.rows i).map f
  columns := B.columns
  isUnit_det i := by
    rw [Matrix.submatrix_map, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
    exact (B.isUnit_det i).map f

/-- The value is natural. -/
theorem value_map {S : Type u} [CommRing S] [Algebra k S] (f : R →ₐ[k] S)
    (s : Γ(ρ.determinantLine j N, ⊤)) : (B.map f).value s = f (B.value s) := by
  have e := ρ.map_ambientPoint N B.rows B.columns B.isUnit_det f (B.map f).isUnit_det
  have hm : (B.map f).minor j (B.columns j) = f (B.minor j (B.columns j)) := by
    change (((B.rows j).map f).submatrix id (B.columns j)).det = _
    rw [Matrix.submatrix_map, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
  have ha := ambientPoint_le_ambientChart ρ j N B.rows B.columns B.isUnit_det (B.isUnit_det j)
  refine Eq.trans ?_ (map_mul f _ _).symm
  refine congrArg₂ (· * ·) ?_ hm
  have hb : ⊤ ≤ (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ B.point) ⁻¹ᵁ
      ρ.ambientChart j N ⟨ULift.up (B.dim j), B.columns j⟩ := fun x _ => ha (Set.mem_univ _)
  exact (pointValue_congr s _ e.symm _ hb).trans (pointValue_comp s _ B.point ha f.toRingHom hb)

end SubspaceFrame

/-- Matrices with proportional minors give the same point of the Grassmannian. -/
theorem chartPoint_eq_of_minors {k R ι : Type u} [CommRing k] [CommRing R] [Algebra k R] {d : ℕ}
    {M M' : Matrix (Fin d) ι R} {J : Fin d → ι} (hJ : IsUnit (M.submatrix id J).det)
    (hJ' : IsUnit (M'.submatrix id J).det)
    (e : ∀ J', (M.submatrix id J').det * Ring.inverse (M.submatrix id J).det =
      (M'.submatrix id J').det * Ring.inverse (M'.submatrix id J).det) :
    Grassmannian.chartPoint (k := k) M J hJ = Grassmannian.chartPoint M' J hJ' := by
  have key : ∀ (A : Matrix (Fin d) ι R) (a : Fin d) (i : ι), ((A.submatrix id J)⁻¹ * A) a i =
      (A.submatrix id (Function.update J a i)).det * Ring.inverse (A.submatrix id J).det := by
    intro A a i
    rw [Grassmannian.submatrix_update_eq, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec,
      Matrix.inv_def, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have h : (M.submatrix id J)⁻¹ * M = (M'.submatrix id J)⁻¹ * M' :=
    Matrix.ext fun a i => by rw [key, key, e]
  have hu : ∀ {A : Matrix (Fin d) ι R} (hA : IsUnit (A.submatrix id J).det),
      IsUnit (((A.submatrix id J)⁻¹ * A).submatrix id J).det := fun {A} hA => by
    rw [Matrix.submatrix_mul _ _ id id J Function.bijective_id, Matrix.submatrix_id_id,
      Matrix.nonsing_inv_mul _ hA, Matrix.det_one]
    exact isUnit_one
  rw [← Grassmannian.chartPoint_mul M (Matrix.isUnit_nonsing_inv_det _ hJ) J hJ (hu hJ),
    ← Grassmannian.chartPoint_mul M' (Matrix.isUnit_nonsing_inv_det _ hJ') J hJ' (hu hJ')]
  simp only [h]

namespace SubspaceFrame

variable (B : SubspaceFrame ρ N R) {j : Fin ρ.count}

/-- **The determinant lines are very ample**: their global sections, up to a common factor, separate
the points with values in any algebra. -/
theorem point_eq_of_value (B' : SubspaceFrame ρ N R) (u : Fin ρ.count → Rˣ)
    (e : ∀ (i : Fin ρ.count) (s : Γ(ρ.determinantLine i N, ⊤)), B'.value s = u i * B.value s) :
    B.point = B'.point := by
  by_cases hd : B.dim = B'.dim
  · obtain ⟨d, M, I, h⟩ := B
    obtain ⟨d', M', I', h'⟩ := B'
    obtain rfl : d = d' := hd
    have key : ∀ i J, ((M' i).submatrix id J).det =
        u i * ((M i).submatrix id J).det := fun i J => by
      have h₁ : SubspaceFrame.value ⟨d, M, I, h⟩ (coordinateSection ρ i N ⟨ULift.up (d i), J⟩) =
        ((M i).submatrix id J).det :=
          value_coordinateSection (⟨d, M, I, h⟩ : SubspaceFrame ρ N R) J
      have h₂ : SubspaceFrame.value ⟨d, M', I', h'⟩ (coordinateSection ρ i N
        ⟨ULift.up (d i), J⟩) = ((M' i).submatrix id J).det :=
          value_coordinateSection (⟨d, M', I', h'⟩ : SubspaceFrame ρ N R) J
      exact h₂.symm.trans ((e i _).trans (congrArg _ h₁))
    have hI : ∀ i, IsUnit ((M' i).submatrix id (I i)).det := fun i => by
      rw [key]; exact (u i).isUnit.mul (h i)
    refine ρ.ambient_hom_ext N ?_ fun i => ?_
    · rw [MatrixRealisation.ambientPoint_hom, MatrixRealisation.ambientPoint_hom]
    rw [MatrixRealisation.ambientPoint_factor, MatrixRealisation.ambientPoint_factor]
    refine congrArg (· ≫ _) ((chartPoint_eq_of_minors (h i) (hI i) fun J => ?_).trans
      (Grassmannian.point_eq_point (M' i) _ _ _ _ _ _))
    refine ((hI i).mul (h i)).mul_right_cancel ?_
    have h1 := Ring.inverse_mul_cancel _ (h i)
    have h2 := Ring.inverse_mul_cancel _ (hI i)
    linear_combination ((M i).submatrix id J).det * ((M' i).submatrix id (I i)).det * h1 -
      ((M' i).submatrix id J).det * ((M i).submatrix id (I i)).det * h2 -
      ((M i).submatrix id (I i)).det * key i J + ((M i).submatrix id J).det * key i (I i)
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hd
    have h0 := e i (coordinateSection ρ i N ⟨ULift.up (B.dim i), B.columns i⟩)
    rw [value_coordinateSection, B'.value_coordinateSection_of_ne _ (Ne.symm hi)] at h0
    have : Subsingleton R := subsingleton_of_zero_eq_one
      (isUnit_zero_iff.1 (h0 ▸ (u i).isUnit.mul (B.isUnit_det i)))
    have : IsEmpty (Spec (CommRingCat.of R)) := inferInstanceAs (IsEmpty (PrimeSpectrum R))
    exact isInitialOfIsEmpty.hom_ext _ _

/-- The subspaces with the new top slots added, in the next level. -/
def succ : SubspaceFrame ρ (N + 1) R where
  dim i := ⟨B.dim i + ρ.size i, ρ.add_size_lt N i (B.dim i)⟩
  rows i := Grassmannian.blockMatrix (B.rows i) (ρ.size i) * ρ.slotMatrix i N R
  columns i := succColumns ρ N (B.columns i)
  isUnit_det i := (det_succColumns ρ N (B.rows i) (B.columns i)).symm ▸ B.isUnit_det i

/-- **The lines of the levels are compatible**: a coordinate of the next level with the new top
slots in its list restricts to the coordinate of this level without them. -/
theorem value_succ (J : Fin (B.dim j) → ρ.Slots j N) :
    B.point ≫ (ρ.ambientInclusion N k).left = B.succ.point ∧
      B.succ.value (coordinateSection ρ j (N + 1) ⟨ULift.up (B.succ.dim j), succColumns ρ N J⟩) =
        B.value (coordinateSection ρ j N ⟨ULift.up (B.dim j), J⟩) :=
  ⟨ambientPoint_ambientInclusion ρ N B.rows B.columns B.isUnit_det,
    (B.succ.value_coordinateSection (succColumns ρ N J)).trans
      ((det_succColumns ρ N (B.rows j) J).trans (B.value_coordinateSection J).symm)⟩

omit [Algebra k R] in
/-- **The fibre is the top exterior power of the quotient**: at a subspace `V` of `k^m` a section of
the determinant line gives the element `ω` of `det(k^m/V)` for which the value is
`det V ∧ ω / det k^m`, with the given order of the slots. -/
theorem determinantLine_fibre (B : SubspaceFrame ρ N k) (s : Γ(ρ.determinantLine j N, ⊤)) {e : ℕ}
    (ε : Fin (B.dim j) ⊕ Fin e ≃ ρ.Slots j N) :
    ∃! ω : Module.determinantLine k
        ((ρ.Slots j N → k) ⧸ Submodule.span k (Set.range (B.rows j).row)),
      ∀ w : Matrix (Fin e) (ρ.Slots j N) k, (((B.rows j).fromRows w).submatrix id ε).det • ω.1 =
        B.value s • ExteriorAlgebra.ιMulti k e fun i => Submodule.Quotient.mk (w i) :=
  Module.existsUnique_determinantLine_quotient (LinearIndependent.of_comp
    (LinearMap.funLeft k k (B.columns j))
    (Matrix.linearIndependent_rows_of_det_ne_zero (B.isUnit_det j).ne_zero)) ε (B.value s)

omit [Algebra k R] in
/-- **At the lattice `L` of a bounded loop** the fibre is `det(t⁻ᴺ Λ₀ / L)`. -/
theorem determinantLine_loopPoint (B : SubspaceFrame ρ N k) (g : LoopGroup k H k)
    (h : ∀ i, ρ.window N g i = Submodule.span k (Set.range (B.rows i).row))
    (s : Γ(ρ.determinantLine j N, ⊤)) {e : ℕ} (ε : Fin (B.dim j) ⊕ Fin e ≃ ρ.Slots j N) :
    (ρ.loopPoint N g).left = B.point ∧
      ∃! ω : Module.determinantLine k ((ρ.Slots j N → k) ⧸ ρ.window N g j),
        ∀ w : Matrix (Fin e) (ρ.Slots j N) k, (((B.rows j).fromRows w).submatrix id ε).det • ω.1 =
          B.value s • ExteriorAlgebra.ιMulti k e fun i => Submodule.Quotient.mk (w i) := by
  refine ⟨(ρ.loopPoint_left_eq_ambientPoint_iff B.isUnit_det g).2 h, ?_⟩
  rw [h j]
  exact determinantLine_fibre B s ε

end SubspaceFrame

end Values

section Line

open GLTwoSchubert
open Polynomial LaurentPolynomial

variable (k : Type) [Field k]

/-- A frame of the lattices on the other chart of the line: `e₀` and `t⁻¹ e₀ + y e₁`. -/
def frameAtInfinity {R : Type} [CommRing R] (y : R) : Matrix (Fin 2) Slot R :=
  Matrix.of ![fun p => if p = slot 0 1 then 1 else 0,
    fun p => if p = slot 0 0 then 1 else if p = slot 1 1 then y else 0]

/-- The columns of a unit minor of that frame. -/
def minorAtInfinity : Fin 2 → Slot := ![slot 0 1, slot 0 0]

/-- That minor is a unit. -/
theorem isUnit_minorAtInfinity {R : Type} [CommRing R] (y : R) :
    IsUnit ((frameAtInfinity y).submatrix id minorAtInfinity).det := by
  rw [Matrix.det_fin_two]
  simp [frameAtInfinity, minorAtInfinity, slot, ULift.ext_iff, Prod.ext_iff]

/-- The minors of the frame of the line. -/
theorem det_frame {R : Type} [CommRing R] (c : R) :
    ((frame c).submatrix id minor).det = 1 ∧
      ((frame c).submatrix id minorAtInfinity).det = c := by
  constructor <;>
  · rw [Matrix.det_fin_two]
    simp [frame, minor, minorAtInfinity, slot, ULift.ext_iff, Prod.ext_iff]

/-- The lattices of the loops `[[1, c t⁻¹], [0, 1]]`. -/
def lineFrame {R : Type} [CommRing R] (c : R) : SubspaceFrame (standard k) 1 R where
  dim _ := ⟨2, two_lt⟩
  rows _ := frame c
  columns _ := minor
  isUnit_det _ := isUnit_minor c

/-- They are the points of these loops. -/
theorem lineFrame_point (c : k) :
    ((standard k).loopPoint 1 (line k k c)).left = (lineFrame k c).point := by
  refine ((standard k).loopPoint_left_eq_ambientPoint_iff
    (lineFrame k c).isUnit_det _).2 fun i => ?_
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact (span_frame k c).symm

/-- **Constants and the coordinate of the line are restrictions** of Plücker coordinates. -/
theorem value_lineFrame_coordinateSection :
    (lineFrame k (X : k[X])).value (coordinateSection (standard k) (0 : Fin 1) 1
        ⟨ULift.up ⟨2, two_lt⟩, minor⟩) = 1 ∧
      (lineFrame k (X : k[X])).value (coordinateSection (standard k) (0 : Fin 1) 1
        ⟨ULift.up ⟨2, two_lt⟩, minorAtInfinity⟩) = X :=
  ⟨((lineFrame k (X : k[X])).value_coordinateSection (j := (0 : Fin 1)) minor).trans
      (det_frame X).1,
    ((lineFrame k (X : k[X])).value_coordinateSection (j := (0 : Fin 1)) minorAtInfinity).trans
      (det_frame X).2⟩

/-- A polynomial in `T⁻¹` has no term of positive degree. -/
theorem coeff_aeval_T_neg_one (q : k[X]) (n : ℕ) :
    (Polynomial.aeval (T (-1) : k[T;T⁻¹]) q).coeff ((n : ℤ) + 1) = 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add (Polynomial.aeval (T (-1) : k[T;T⁻¹])), AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hp, hq, add_zero]
  | monomial i a =>
    rw [Polynomial.aeval_monomial, LaurentPolynomial.algebraMap_apply, T_pow,
      ← single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    exact if_neg (by omega)

/-- **The degree is one**: the global sections of the determinant line restrict to polynomials of
degree at most one on the line of lattices. -/
theorem natDegree_value_lineFrame_le (s : Γ((standard k).determinantLine (0 : Fin 1) 1, ⊤)) :
    ((lineFrame k (X : k[X])).value s).natDegree ≤ 1 := by
  let L := k[T;T⁻¹]
  let ρ := standard k
  let f : k[X] →ₐ[k] L := Polynomial.toLaurentAlg
  let f' : k[X] →ₐ[k] L := Polynomial.aeval (T (-1))
  have hf : (frame (Polynomial.X : k[X])).map f = frame (T 1 : L) := by
    refine Matrix.ext fun b p => ?_
    fin_cases b <;> simp [frame, f]
    split_ifs <;> first | rfl | exact Polynomial.toLaurent_X | exact map_one _
  have hf' : (frameAtInfinity (Polynomial.X : k[X])).map f' = frameAtInfinity (T (-1) : L) := by
    refine Matrix.ext fun b p => ?_
    fin_cases b <;> simp [frameAtInfinity, f']
    split_ifs <;> simp
  let D : Matrix (Fin 2) (Fin 2) L := Matrix.diagonal ![1, T 1]
  have hmul : D * frameAtInfinity (T (-1) : L) = frame (T 1) := by
    refine Matrix.ext fun b p => ?_
    have hT' : (T 1 : L) * T (-1) = 1 := by rw [← T_add]; exact T_zero
    fin_cases b <;> simp [D, Matrix.diagonal_mul, frame, frameAtInfinity, hT']
  have hdet : D.det = T 1 := by simp [D, Fin.prod_univ_two]
  let B : SubspaceFrame ρ 1 k[X] :=
    ⟨fun _ => ⟨2, two_lt⟩, fun _ => frameAtInfinity X, fun _ => minorAtInfinity,
      fun _ => isUnit_minorAtInfinity _⟩
  let C : SubspaceFrame ρ 1 L := (B.map f').changeBasis (fun _ => D) fun _ =>
    show IsUnit D.det from hdet ▸ isUnit_T 1
  have hC : ∀ (M : ∀ i, Matrix (Fin (C.dim i)) (ρ.Slots i 1) L)
      (hM : ∀ i, IsUnit ((M i).submatrix id minor).det),
      (M = fun _ => (frame (X : k[X])).map f) →
      SubspaceFrame.value ⟨C.dim, M, fun _ => minor, hM⟩ s =
        ((lineFrame k (X : k[X])).map f).value s := by
    rintro M hM rfl
    rfl
  have hrows : C.rows = fun _ => (frame (X : k[X])).map f := funext fun _ =>
    ((congrArg (_ * ·) hf').trans hmul).trans hf.symm
  have hm : ∀ i, IsUnit (C.minor i minor) := fun i =>
    (congrArg (fun M : Matrix (Fin 2) Slot L => IsUnit (M.submatrix id minor).det)
      ((congrFun hrows i).trans hf)).mpr (isUnit_minor _)
  have key : f ((lineFrame k (X : k[X])).value s) = T 1 * f' (B.value s) := by
    rw [← SubspaceFrame.value_map, ← hC C.rows hm hrows, C.value_columns hm]
    exact ((B.map f').value_changeBasis _ _ s).trans (congrArg₂ (· * ·) hdet (B.value_map f' s))
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e := congrArg (fun x : L => x.coeff (((m + 2 : ℕ) : ℤ))) key
  rw [mul_comm, coeff_mul_T, show (((m + 2 : ℕ) : ℤ)) - 1 = (m : ℤ) + 1 by push_cast; ring,
    coeff_aeval_T_neg_one, show f ((lineFrame k (X : k[X])).value s) = Polynomial.toLaurent _ from
      Polynomial.toLaurentAlg_apply _, LaurentPolynomial.coeff_toLaurent] at e
  exact (Finsupp.mapDomain_apply Nat.castEmbedding.injective _ (m + 2)).symm.trans e

end Line

section Class

open DerivedGeometry DerivedCategory

attribute [local instance] SheafOfModules.hasExt MatrixRealisation.smooth_latticeAmbient

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (j : Fin ρ.count)

/-- At level zero there is one chart. -/
theorem subsingleton_chartIndex : Subsingleton (ρ.ChartIndex j 0) := by
  have hs : IsEmpty (ρ.Slots j 0) := ⟨fun x => x.down.2.elim0⟩
  have h0 : Fintype.card (ρ.Slots j 0) = 0 := Fintype.card_eq_zero
  refine ⟨fun a b => ?_⟩
  obtain ⟨⟨d⟩, J⟩ := a
  obtain ⟨⟨d'⟩, J'⟩ := b
  have e : d = d' := Fin.ext (by have := d.2; have := d'.2; omega)
  subst e
  have : IsEmpty (Fin (d : ℕ)) := ⟨fun a => isEmptyElim (J a)⟩
  obtain rfl : J = J' := funext fun a => isEmptyElim a
  rfl

variable [CharZero k]

/-- **The class is minus the class of the determinant line**, the very ample one. -/
theorem determinantClass_eq_neg (N : ℕ) :
    ρ.determinantClass j N = -chernClass (ρ.latticeAmbient N k) (ρ.determinantLine j N)
      (ρ.hasFrames_determinantLine j N) :=
  chernClass_dual (ρ.hasFrames_determinantLine j N)

/-- A global frame of the determinant line makes the class zero. -/
theorem determinantClass_eq_zero_of_isFrame {N : ℕ} {e : Γ(ρ.determinantLine j N, ⊤)}
    (he : IsFrame (ρ.determinantLine j N) e) : ρ.determinantClass j N = 0 := by
  have hL := ρ.hasFrames_determinantLine j N
  have one : ∀ (T : (ρ.latticeAmbient N k).left.Opens) (u : Γ((ρ.latticeAmbient N k).left, T)),
      (ρ.determinantLine j N).presheaf.map (homOfLE le_top).op e =
        u • (ρ.determinantLine j N).presheaf.map (homOfLE le_top).op e → u = 1 := fun T u h =>
    (he T le_top).1 (h.symm.trans (one_smul _ _).symm)
  rw [determinantClass_eq_neg, neg_eq_zero]
  exact add_eq_left.1 (chernClass_eq_add_of_frames (κ := PUnit) (U := fun _ => ⊤) (e := fun _ => e)
    (e' := fun _ => e) (e'' := fun _ => e) ciSup_const (fun _ => he) (fun _ => he)
    (fun _ _ T _ _ _ u v hu hv => by
      rw [one T u hu, one T v hv, one_mul]
      exact (one_smul _ _).symm) (fun _ => he) hL hL hL).symm

/-- At level zero the class is zero. -/
theorem determinantClass_zero : ρ.determinantClass j 0 = 0 := by
  have := subsingleton_chartIndex ρ j
  let c : ρ.ChartIndex j 0 := ⟨ULift.up ⟨0, Nat.succ_pos _⟩, Fin.elim0⟩
  have htop : ρ.ambientChart j 0 c = ⊤ :=
    top_le_iff.1 ((ρ.iSup_ambientChart j 0).ge.trans (iSup_le fun a => by
      rw [Subsingleton.elim a c]))
  have key : ∀ (V : (ρ.latticeAmbient 0 k).left.Opens) (e : Γ(ρ.determinantLine j 0, V)),
      V = ⊤ → IsFrame (ρ.determinantLine j 0) e → ρ.determinantClass j 0 = 0 := by
    rintro V e rfl he
    exact determinantClass_eq_zero_of_isFrame ρ j he
  obtain ⟨σ, hσ⟩ := exists_coordinates ρ j 0
  exact key _ _ htop (hσ c).1

/-- **The classes of the levels are compatible**: the class of level `N + 1` restricts to that of
level `N`. -/
theorem map_determinantClass_ambientInclusion (N : ℕ)
    [HasDerivedCategory.{w}
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (N + 1) k)))]
    [HasDerivedCategory.{w'}
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))] :
    ShiftedHom.map (ρ.determinantClass j (N + 1)).hom
          (derivedInverseImage (ρ.ambientInclusion N k)) ≫
        (derivedInverseImageStructureModuleIso (ρ.ambientInclusion N k)).hom⟦((2 : ℕ) : ℤ)⟧' =
      (derivedInverseImageStructureModuleIso (ρ.ambientInclusion N k)).hom ≫
        (ρ.determinantClass j N).hom := by
  rw [map_determinantClass_comp, chernClass_pulledDeterminantLine_ambientInclusion]

/-- The multiplicative group realised by its standard character. -/
@[reducible]
def gmRealisation (k : Type u) [Field k] :
    MatrixRealisation k (AddMonoidAlgebra k (ULift.{u} ℤ)) where
  count := 1
  size _ := 1
  coeff _ _ _ := AddMonoidAlgebra.single (ULift.up 1) 1
  isComatrix _ := by
    refine ⟨fun i l => ?_, fun i l => ?_⟩
    · simp
    · simp [Subsingleton.elim i l]
  generates := by
    have h1 : AddMonoidAlgebra.single (ULift.up (1 : ℤ)) (1 : k) ∈ Algebra.adjoin k
        (⋃ _j : Fin 1, ⋃ _a : Fin 1, ⋃ _b : Fin 1,
          ({AddMonoidAlgebra.single (ULift.up (1 : ℤ)) (1 : k), HopfAlgebra.antipode k
            (AddMonoidAlgebra.single (ULift.up (1 : ℤ)) (1 : k))} : Set _)) :=
      Algebra.subset_adjoin (by simp)
    have h2 : AddMonoidAlgebra.single (ULift.up (-1 : ℤ)) (1 : k) ∈ Algebra.adjoin k
        (⋃ _j : Fin 1, ⋃ _a : Fin 1, ⋃ _b : Fin 1,
          ({AddMonoidAlgebra.single (ULift.up (1 : ℤ)) (1 : k), HopfAlgebra.antipode k
            (AddMonoidAlgebra.single (ULift.up (1 : ℤ)) (1 : k))} : Set _)) := by
      refine Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨0, Set.mem_iUnion.2 ⟨0,
        Set.mem_iUnion.2 ⟨0, Or.inr ?_⟩⟩⟩)
      simp only [Set.mem_singleton_iff, AddMonoidAlgebra.antipode_single]
      simp only [HopfAlgebraStruct.antipode]
      rfl
    have key : ∀ n : ℤ, AddMonoidAlgebra.single (ULift.up n) (1 : k) ∈ Algebra.adjoin k
        (⋃ _j : Fin 1, ⋃ _a : Fin 1, ⋃ _b : Fin 1,
          ({AddMonoidAlgebra.single (ULift.up (1 : ℤ)) (1 : k), HopfAlgebra.antipode k
            (AddMonoidAlgebra.single (ULift.up (1 : ℤ)) (1 : k))} : Set _)) := by
      intro n
      induction n using Int.induction_on with
      | zero => exact one_mem _
      | succ m hm =>
        have := mul_mem hm h1
        rwa [AddMonoidAlgebra.single_mul_single, one_mul] at this
      | pred m hm =>
        have := mul_mem hm h2
        rwa [AddMonoidAlgebra.single_mul_single, one_mul] at this
    refine eq_top_iff.2 fun f _ => ?_
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add f g hf hg => exact add_mem (hf trivial) (hg trivial)
    | single a b =>
      obtain ⟨n⟩ := a
      have := Subalgebra.smul_mem _ (key n) b
      rwa [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one] at this

/-- For the standard realisation of the multiplicative group the class of level one is not zero. -/
theorem determinantClass_gmRealisation (k : Type u) [Field k] [CharZero k] :
    (gmRealisation k).determinantClass (0 : Fin 1) 1 ≠ 0 :=
  (gmRealisation k).determinantClass_ne_zero_of_size_eq_one (0 : Fin 1)
    (fun i => Subsingleton.elim (α := Fin 1) i 0) rfl

/-- The line of level one has no global frame there. -/
theorem determinantLine_gmRealisation (k : Type u) [Field k] [CharZero k]
    (e : Γ((gmRealisation k).determinantLine (0 : Fin 1) 1, ⊤)) :
    ¬ IsFrame ((gmRealisation k).determinantLine (0 : Fin 1) 1) e := fun he =>
  determinantClass_gmRealisation k
    (determinantClass_eq_zero_of_isFrame (gmRealisation k) (0 : Fin 1) he)

/-- **The sign**: the class is not that of the determinant line. -/
theorem determinantClass_ne_chernClass (k : Type u) [Field k] [CharZero k] :
    (gmRealisation k).determinantClass (0 : Fin 1) 1 ≠
      chernClass ((gmRealisation k).latticeAmbient 1 k)
        ((gmRealisation k).determinantLine (0 : Fin 1) 1)
        ((gmRealisation k).hasFrames_determinantLine (0 : Fin 1) 1) := by
  intro e
  have h := determinantClass_eq_neg (gmRealisation k) (0 : Fin 1) 1
  rw [← e] at h
  have h2 := eq_neg_iff_add_eq_zero.1 h
  rw [← two_smul k] at h2
  exact determinantClass_gmRealisation k ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

end Class

section LatticeLine

open DerivedGeometry DerivedCategory GLTwoSchubert

attribute [local instance] SheafOfModules.hasExt MatrixRealisation.smooth_latticeAmbient

variable (k : Type) [Field k]

/-- The slots of the lattices of the line among those of level one: the moving plane, spanned by
`t⁻¹ e₀` and `e₁`, and the fixed line of `e₀`. -/
def latticeSlots :
    (gmRealisation k).Slots (0 : Fin 1) 1 ⊕ Fin 1 → (standard k).Slots (0 : Fin 1) 1 :=
  Sum.elim (fun x => slot ⟨x.down.2, x.down.2.2⟩ ⟨x.down.2, x.down.2.2⟩) fun _ => slot 0 1

/-- These slots are distinct. -/
theorem latticeSlots_injective : Function.Injective (latticeSlots k) := by
  rintro (⟨⟨a, s⟩⟩ | x) (⟨⟨b, t⟩⟩ | y) e
  · obtain rfl : a = b := Fin.ext (by
      have := a.2
      have := b.2
      simp only [gmRealisation] at *
      omega)
    fin_cases s <;> fin_cases t <;> first | rfl | simp [latticeSlots, slot, ULift.ext_iff] at e
  · fin_cases s <;> simp [latticeSlots, slot, ULift.ext_iff] at e
  · fin_cases t <;> simp [latticeSlots, slot, ULift.ext_iff] at e
  · rw [Subsingleton.elim x y]

/-- The matrix placing the plane and the fixed line in the slots. -/
def latticeMatrix : Matrix ((gmRealisation k).Slots (0 : Fin 1) 1 ⊕ Fin 1)
    ((standard k).Slots (0 : Fin 1) 1) k :=
  Matrix.of fun x y => if latticeSlots k x = y then 1 else 0

/-- It has a right inverse. -/
theorem latticeMatrix_rightInverse :
    ∃ D : Matrix ((standard k).Slots (0 : Fin 1) 1)
      ((gmRealisation k).Slots (0 : Fin 1) 1 ⊕ Fin 1) k, latticeMatrix k * D = 1 := by
  refine ⟨(latticeMatrix k).transpose, ?_⟩
  ext x y
  simp [latticeMatrix, Matrix.mul_apply, Matrix.one_apply, (latticeSlots_injective k).eq_iff,
    eq_comm]

/-- Adding the fixed line raises the dimension by one. -/
theorem latticeDim_lt (d : Fin (Fintype.card ((gmRealisation k).Slots (0 : Fin 1) 1) + 1)) :
    d.1 + 1 < Fintype.card ((standard k).Slots (0 : Fin 1) 1) + 1 := by
  have := d.2
  simp only [MatrixRealisation.Slots, Fintype.card_ulift, Fintype.card_prod,
    Fintype.card_fin] at this ⊢
  omega

open Limits in
/-- On one factor, a subspace goes to its sum with `b` fixed lines, placed by a matrix. -/
def blockFactorMap {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {b : ℕ}
    (G : Matrix (ι ⊕ Fin b) κ k) (hG : ∃ D : Matrix κ (ι ⊕ Fin b) k, G * D = 1)
    (hd : ∀ d : Fin (Fintype.card ι + 1), d.1 + b < Fintype.card κ + 1) :
    latticeFactor k ι ⟶ latticeFactor k κ :=
  Over.homMk (Sigma.desc fun d : Fin (Fintype.card ι + 1) =>
      (Grassmannian.extend k ι d.1 b ≫
        Grassmannian.substitution (d.1 + b) (RingHom.id k) G hG) ≫
      Sigma.ι (fun d : Fin (Fintype.card κ + 1) => (grassmannianScheme k κ d).left)
        ⟨d.1 + b, hd d⟩)
    (Sigma.hom_ext _ _ fun d => by
      dsimp only [latticeFactor, grassmannianScheme, Over.mk_left, Over.mk_hom]
      erw [Sigma.ι_desc_assoc, Category.assoc, Category.assoc, Sigma.ι_desc, Sigma.ι_desc]
      refine (congrArg (Grassmannian.extend k _ d.1 b ≫ ·)
        (Grassmannian.substitution_toBase (d.1 + b) (RingHom.id k) _ _)).trans ?_
      simp [Grassmannian.extend_toBase])

open Limits in
/-- The line of lattices: a subspace `L` of the plane of `t⁻¹ e₀` and `e₁` goes to `L + k e₀`. It
is stable under `t`, so is a lattice. -/
def latticeLine : (gmRealisation k).latticeAmbient 1 k ⟶ (standard k).latticeAmbient 1 k :=
  Pi.lift fun i : Fin (standard k).count =>
    Pi.π (fun j : Fin (gmRealisation k).count => latticeFactor k ((gmRealisation k).Slots j 1))
        (0 : Fin 1) ≫
      blockFactorMap k
        (κ := (standard k).Slots i 1) (ι := (gmRealisation k).Slots (0 : Fin 1) 1)
        (latticeMatrix k) (latticeMatrix_rightInverse k) (latticeDim_lt k)

/-- It is a block map. -/
theorem isBlockMap_latticeLine : IsBlockMap (gmRealisation k) (0 : Fin 1) 1 (ρ' := standard k)
    (j' := (0 : Fin 1)) (latticeMatrix k) (latticeDim_lt k) (latticeMatrix_rightInverse k)
    (latticeLine k) :=
  ⟨(blockFactorMap k (latticeMatrix k) (latticeMatrix_rightInverse k) (latticeDim_lt k)).left,
    congrArg Over.Hom.left (Limits.Pi.lift_π _ (0 : Fin 1)), fun d => Limits.Sigma.ι_desc _ d⟩

/-- A minor and the fixed line give a minor of the lattice. -/
theorem det_latticeMatrix {R : Type} [CommRing R] [Algebra k R] {d : ℕ}
    (M : Matrix (Fin d) ((gmRealisation k).Slots (0 : Fin 1) 1) R)
    (J : Fin d → (gmRealisation k).Slots (0 : Fin 1) 1) :
    ((Grassmannian.blockMatrix M 1 * (latticeMatrix k).map (algebraMap k R)).submatrix id
      (latticeSlots k ∘ Sum.map J id ∘ finSumFinEquiv.symm)).det = (M.submatrix id J).det := by
  refine (congrArg Matrix.det (Matrix.ext fun a l => ?_)).trans
    (Grassmannian.det_blockMatrix_submatrix M J)
  simp [Matrix.mul_apply, latticeMatrix, apply_ite (algebraMap k R),
    (latticeSlots_injective k).eq_iff]

/-- The matrix of a line of the plane on the chart of `e₁`. -/
def planeLine (c : k) : Matrix (Fin 1) ((gmRealisation k).Slots (0 : Fin 1) 1) k :=
  Matrix.of fun _ x => ![c, 1] ⟨x.down.2, x.down.2.2⟩

/-- The column of the minor of that chart. -/
def planeColumn : Fin 1 → (gmRealisation k).Slots (0 : Fin 1) 1 :=
  fun _ => ⟨(⟨0, Nat.one_pos⟩, ⟨1, by decide⟩)⟩

/-- That minor is a unit. -/
theorem isUnit_planeColumn (c : k) : IsUnit ((planeLine k c).submatrix id (planeColumn k)).det := by
  simp [planeLine, planeColumn]

/-- The block matrix of a line of the plane is the frame of the loop `[[1, c t⁻¹], [0, 1]]` with
the rows exchanged. -/
theorem blockMatrix_planeLine (c : k) :
    Grassmannian.blockMatrix (planeLine k c) 1 * (latticeMatrix k).map (algebraMap k k) =
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) k) * frame c := by
  refine Matrix.ext fun a p => ?_
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.mul_apply, Fin.sum_univ_two,
    ← (Equiv.ulift.trans (Equiv.uniqueProd (Fin 2) (Fin 1)) :
      (gmRealisation k).Slots (0 : Fin 1) 1 ≃ Fin 2).symm.sum_comp, Fin.sum_univ_two]
  obtain ⟨⟨u, v⟩⟩ := p
  fin_cases a <;> fin_cases u <;> fin_cases v <;>
    simp [latticeMatrix, latticeSlots, planeLine, Grassmannian.blockMatrix, frame, slot,
      finSumFinEquiv, Fin.addCases]

/-- The plane has lines. -/
theorem planeDim_lt : 1 < Fintype.card ((gmRealisation k).Slots (0 : Fin 1) 1) + 1 := by simp

/-- **The line lies in the affine Grassmannian**: the point of the line `(c : 1)` of the plane goes
to the point of the lattice of the loop `[[1, c t⁻¹], [0, 1]]`. -/
theorem latticeLine_loopPoint (c : k) :
    (gmRealisation k).ambientPoint (K := k) 1 (R := k)
        (d := fun _ => ⟨1, planeDim_lt k⟩)
        (fun _ => planeLine k c) (fun _ => planeColumn k) (fun _ => isUnit_planeColumn k c) ≫
      (latticeLine k).left = ((standard k).loopPoint 1 (line k k c)).left := by
  refine Eq.trans ?_ (((standard k).loopPoint_left_eq_ambientPoint_iff
    (d := fun _ => ⟨2, two_lt⟩) (M := fun _ => frame c) (J' := fun _ => minor)
    (fun _ => isUnit_minor c) (line k k c)).2 fun i => ?_).symm
  swap
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact (span_frame k c).symm
  refine (standard k).ambient_hom_ext 1 ?_ fun i => ?_
  · rw [Category.assoc, Over.w, MatrixRealisation.ambientPoint_hom,
      MatrixRealisation.ambientPoint_hom]
  obtain ⟨φ, hφ, hι⟩ := isBlockMap_latticeLine k
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rw [Category.assoc, hφ, ← Category.assoc, MatrixRealisation.ambientPoint_factor,
    MatrixRealisation.ambientPoint_factor, Category.assoc, hι, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  have hblock : IsUnit ((Grassmannian.blockMatrix (planeLine k c) 1).submatrix id
      (Sum.map (planeColumn k) id ∘ finSumFinEquiv.symm)).det := by
    rw [Grassmannian.det_blockMatrix_submatrix]; exact isUnit_planeColumn k c
  have hswap : IsUnit (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) k).det := by
    simp [Matrix.det_fin_two]
  have hJ : IsUnit ((Grassmannian.blockMatrix (planeLine k c) 1 *
      (latticeMatrix k).map (algebraMap k k)).submatrix id minor).det := by
    rw [blockMatrix_planeLine, Matrix.submatrix_mul _ _ id id minor Function.bijective_id,
      Matrix.submatrix_id_id, Matrix.det_mul]
    exact hswap.mul (isUnit_minor c)
  rw [Grassmannian.chartPoint_extend (planeLine k c) (planeColumn k) _ _ hblock,
    Grassmannian.chartPoint_substitution (RingHom.comp_id _) (latticeMatrix k)
      (latticeMatrix_rightInverse k) _ _ hblock minor hJ]
  simp only [blockMatrix_planeLine]
  exact Grassmannian.chartPoint_mul (k := k) _ hswap minor (isUnit_minor c) _

variable [CharZero k] in
/-- **On a projective line of lattices** of `GL₂` the class is that of level one of the
multiplicative group. -/
theorem map_determinantClass_latticeLine
    [HasDerivedCategory.{w}
      (SheafOfModules.{0} (differentialOperatorSheaf ((standard k).latticeAmbient 1 k)))]
    [HasDerivedCategory.{w'}
      (SheafOfModules.{0} (differentialOperatorSheaf ((gmRealisation k).latticeAmbient 1 k)))] :
    ShiftedHom.map ((standard k).determinantClass (0 : Fin 1) 1).hom
          (derivedInverseImage (latticeLine k)) ≫
        (derivedInverseImageStructureModuleIso (latticeLine k)).hom⟦((2 : ℕ) : ℤ)⟧' =
      (derivedInverseImageStructureModuleIso (latticeLine k)).hom ≫
        ((gmRealisation k).determinantClass (0 : Fin 1) 1).hom := by
  rw [map_determinantClass_comp]
  exact congrArg (_ ≫ Abelian.Ext.hom ·)
    (chernClass_pulledDeterminantLine_of_isBlockMap (gmRealisation k) (0 : Fin 1) 1
      (isBlockMap_latticeLine k) fun d M J h => ⟨_, (det_latticeMatrix k M J).symm ▸ h⟩)

end LatticeLine

end LanglandsStatement.Satake.DeterminantClassTests

end
