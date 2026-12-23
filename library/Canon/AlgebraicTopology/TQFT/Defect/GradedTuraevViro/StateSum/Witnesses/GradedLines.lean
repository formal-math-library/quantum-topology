import Canon.AlgebraicTopology.TQFT.Defect.GradedTuraevViro.StateSum
import Canon.CategoryTheory.Monoidal.Fusion.ColoredGraph.Sanity

/-!
# The state sum of graded lines

The lines graded by a finite abelian group `Γ` form a spherical fusion category. With the trivial
grading group all its simple objects have degree `1`, and the state sum of a bordism counts the
colourings by elements of `Γ` that sum to zero around each edge.
-/

noncomputable section

namespace GradedTuraevViro.GradedLines

open CategoryTheory MonoidalCategory PivotalCategory SkeletalVecG
open SphericalGraph.VecGRT (val_tensorListAppendIso_hom val_tensorListAppendIso_inv val_legCap)
open scoped SkeletalVecG TensorProduct DirectSum

variable {Γ : Type} [AddCommGroup Γ] {k : Type} [Field k]

attribute [local simp] val_comp val_id val_whiskerLeft val_whiskerRight val_tensorHom
  val_associator_hom val_associator_inv val_leftUnitor_hom val_leftUnitor_inv val_rightUnitor_hom
  val_rightUnitor_inv val_coevaluation val_evaluation val_pivot_hom val_pivot_inv val_eqToHom
  val_tensorListAppendIso_hom val_tensorListAppendIso_inv val_legCap

/-! ### The spherical fusion category of graded lines -/

/-- The pivotal structure with all scalars `1`. -/
instance : PivotalCategory (SkVec Γ k) where
  pivot := SkeletalVecG.pivot
  pivot_naturality {X Y} f := hom_ext (by simp [leftAdjointMate])
  pivot_tensor X Y := hom_ext (by
    simp [leftAdjointMate, leftDualTensorIso, leftDualIso, ExactPairing.tensor_coevaluation,
      ExactPairing.tensor_evaluation, monoidalComp])

theorem val_zero {X Y : SkVec Γ k} : val (0 : X ⟶ Y) = 0 := rfl

theorem val_leftTrace {X : SkVec Γ k} (f : X ⟶ X) : val (leftTrace f) = val f := by
  simp [leftTrace, show ∀ X : SkVec Γ k, val (PivotalCategory.pivot X).hom = 1 from fun _ => rfl]

theorem val_rightTrace {X : SkVec Γ k} (f : X ⟶ X) : val (rightTrace f) = val f := by
  simp [rightTrace, show ∀ X : SkVec Γ k, val (PivotalCategory.pivot X).inv = 1 from fun _ => rfl]

/-- The morphism with a given scalar between lines of one degree. -/
def ofScalar {X Y : SkVec Γ k} (h : toG X = toG Y) (x : k) : X ⟶ Y :=
  SkeletalVecG.mk' x fun h' => absurd h h'

theorem val_ofScalar {X Y : SkVec Γ k} (h : toG X = toG Y) (x : k) :
    val (ofScalar h x : X ⟶ Y) = x := rfl

theorem isScalarSimple (X : SkVec Γ k) : IsScalarSimple k X :=
  ⟨fun a b h => (mul_one a).symm.trans ((congrArg val h).trans (mul_one b)),
    fun f => ⟨val f, hom_ext (mul_one _)⟩⟩

theorem isNondegenerateSpherical : IsNondegenerateSpherical (SkVec Γ k) k where
  leftTrace_eq_rightTrace f := hom_ext (by rw [val_leftTrace, val_rightTrace])
  bijective_smul_id := isScalarSimple _
  finiteDimensional_hom X Y :=
    inferInstanceAs (FiniteDimensional k (homSubmodule k (toG X) (toG Y)))
  nondegenerate X Y := by
    constructor
    · intro f hf
      by_cases h : toG X = toG Y
      · have h1 := congrArg val (show leftTrace (f ≫ ofScalar h.symm 1) = 0 from hf _)
        rw [val_leftTrace, val_comp, val_ofScalar, mul_one] at h1
        exact hom_ext h1
      · exact hom_ext (val_eq_zero_of_ne f h)
    · intro f hf
      by_cases h : toG Y = toG X
      · have h1 := congrArg val (show leftTrace (ofScalar h.symm 1 ≫ f) = 0 from hf _)
        rw [val_leftTrace, val_comp, val_ofScalar, one_mul] at h1
        exact hom_ext h1
      · exact hom_ext (val_eq_zero_of_ne f h)

instance (X Y : SkVec Γ k) : FiniteDimensional k (X ⟶ Y) :=
  inferInstanceAs (FiniteDimensional k (homSubmodule k (toG X) (toG Y)))

/-- The endomorphisms of a line are the scalars. -/
def endEquiv (X : SkVec Γ k) : (X ⟶ X) ≃ₗ[k] k where
  toFun := val
  invFun := ofScalar rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

open scoped Classical in
theorem finrank_hom (X Y : SkVec Γ k) : Module.finrank k (X ⟶ Y) = if X = Y then 1 else 0 := by
  split_ifs with h
  · subst h
    exact (endEquiv X).finrank_eq.trans (Module.finrank_self k)
  · have : Subsingleton (X ⟶ Y) := ⟨fun f g => hom_ext (by
      rw [val_eq_zero_of_ne f h, val_eq_zero_of_ne g h])⟩
    exact Module.finrank_zero_of_subsingleton

instance (X : SkVec Γ k) : Simple X where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · rintro h rfl
      have h1 := congrArg val (IsIso.inv_hom_id (0 : Y ⟶ X))
      rw [val_comp, val_zero, mul_zero, val_id] at h1
      exact zero_ne_one h1
    · intro hf
      have h : toG Y = toG X := by
        by_contra h
        exact hf (hom_ext (val_eq_zero_of_ne f h))
      have h0 : val f ≠ 0 := fun h0 => hf (hom_ext h0)
      exact ⟨ofScalar h.symm (val f)⁻¹, hom_ext (mul_inv_cancel₀ h0), hom_ext (inv_mul_cancel₀ h0)⟩

section EdgeObjects

variable {R : Type*}

theorem val_rotateMultiplicity (l : List (SkVec Γ k)) (B : SkVec Γ k)
    (φ : MultiplicitySpace (l ++ [B])) :
    val (rotateMultiplicity k l B (PivotalCategory.pivot B) φ) = val φ := by
  have h : val φ * val (tensorListAppendIso l [B]).hom * val (tensorListAppendIso [B] l).inv =
      val φ := by
    rw [val_tensorListAppendIso_hom, val_tensorListAppendIso_inv, mul_one, mul_one]
  refine Eq.trans ?_ ((mul_assoc _ _ _).symm.trans h)
  simp [rotateMultiplicity,
    show ∀ X : SkVec Γ k, val (PivotalCategory.pivot X).inv = 1 from fun _ => rfl]

theorem toG_tensorList (l : List (SkVec Γ k)) : toG (tensorList l) = (l.map toG).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    cases l with
    | nil => exact (add_zero _).symm
    | cons b l => rfl

/-- The degree of a signed word of colours. -/
def wordSum (c : R → Γ) (w : List (R × Bool)) : Γ :=
  (w.map fun a => cond a.2 (c a.1) (-c a.1)).sum

theorem wordSum_rotate (c : R → Γ) (w : List (R × Bool)) (n : ℕ) :
    wordSum c (w.rotate n) = wordSum c w := by
  rw [wordSum, List.map_rotate]
  exact (List.rotate_perm _ _).sum_eq

theorem wordSum_invRev (c : R → Γ) (w : List (R × Bool)) :
    wordSum c (FreeGroup.invRev w) = -wordSum c w := by
  induction w with
  | nil => exact neg_zero.symm
  | cons a w ih =>
    have h : wordSum c (FreeGroup.invRev (a :: w)) = wordSum c (FreeGroup.invRev w) +
        cond (!a.2) (c a.1) (-c a.1) := by
      simp [wordSum, FreeGroup.invRev]
    rw [h, ih]
    obtain ⟨r, _ | _⟩ := a <;> simp [wordSum]

theorem val_cast {α : Type*} (F : α → List (SkVec Γ k)) {s t : α} (h : s = t)
    (φ : MultiplicitySpace (F s)) :
    val (cast (congrArg (fun s => MultiplicitySpace (F s)) h) φ) = val φ := by
  subst h
  rfl

end EdgeObjects

variable [Finite Γ]

theorem isSimpleRepresentatives : IsSimpleRepresentatives k (Set.univ : Set (SkVec Γ k)) := by
  classical
  have : Fintype (SkVec Γ k) := Fintype.ofFinite Γ
  refine ⟨fun X _ h => one_ne_zero (congrArg val ((Limits.IsZero.iff_id_eq_zero X).1 h)),
    fun X _ Y _ hXY => ⟨fun e => ?_⟩, fun X Y => ?_⟩
  · have h := congrArg val e.hom_inv_id
    rw [val_comp, val_eq_zero_of_ne e.hom hXY, zero_mul, val_id] at h
    exact zero_ne_one h
  have hs : Function.Surjective (compSum k Set.univ X Y) := fun f =>
    ⟨DirectSum.lof k _ (fun b : (Set.univ : Set (SkVec Γ k)) => (X ⟶ b.1) ⊗[k] (b.1 ⟶ Y))
      ⟨X, trivial⟩ (𝟙 X ⊗ₜ f), by simp [compSum, DirectSum.toModule_lof]⟩
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
  rw [Module.finrank_directSum, finrank_hom]
  simp only [Module.finrank_tensorProduct, finrank_hom]
  rw [Finset.sum_eq_single ⟨X, trivial⟩]
  · simp
  · intro b _ hb
    rw [if_neg (fun h => hb (Subtype.ext h.symm)), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

instance : IsSphericalFusion (SkVec Γ k) k where
  toIsNondegenerateSpherical := isNondegenerateSpherical
  exists_isSimpleRepresentatives := ⟨Set.univ, isSimpleRepresentatives⟩
  finite_simples := ⟨Set.univ, Set.toFinite (α := Γ) _, fun X _ => ⟨X, trivial, ⟨Iso.refl X⟩⟩⟩

/-- The line of degree `g`. -/
def lineOf (k : Type) (g : Γ) : SkVec Γ k := g

variable (Γ k) in
/-- The graded lines with the trivial grading group: every line has degree `1`. -/
def grading : SphericalFusionGrading k (SkVec Γ k) Unit Γ where
  obj := lineOf k
  injective _ _ h := h
  isScalarSimple _ := isScalarSimple _
  isSimpleRepresentatives := by
    rw [show Set.range (lineOf k) = (Set.univ : Set (SkVec Γ k)) from Set.range_id (α := Γ)]
    exact isSimpleRepresentatives
  simple _ := inferInstance
  grading := ⟨fun _ => (), fun _ _ _ _ => rfl⟩

/-! ### The spaces of edges -/

section EdgeSpace

variable {R : Type*}

theorem toG_wordObj (c : R → Γ) (w : List (R × Bool)) :
    toG (tensorList (GradedTuraevViro.wordObj (grading Γ k) c w)) = wordSum c w := by
  rw [toG_tensorList, GradedTuraevViro.wordObj, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
  obtain ⟨r, _ | _⟩ := a <;> rfl

variable (k) in
/-- The scalar of a vector of an edge space. -/
def edgeVal (c : R → Γ) (w : List (R × Bool)) : edgeSpace (grading Γ k) c w →ₗ[k] k where
  toFun v := val (v.1 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem val_eq_edgeVal {c : R → Γ} {w : List (R × Bool)} (v : edgeSpace (grading Γ k) c w)
    (n : ℕ) : val (v.1 n) = edgeVal k c w v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    obtain h | ⟨a, t, h⟩ : w.rotate n = [] ∨ ∃ a t, w.rotate n = a :: t := by
      cases w.rotate n with
      | nil => exact .inl rfl
      | cons a t => exact .inr ⟨a, t, rfl⟩
    · have hw : w = [] := List.rotate_eq_nil_iff.mp h
      subst hw
      have h1 := congrArg val (v.2.1 (n + 1) n (by simp) Nat.modEq_one)
      rwa [val_comp, val_eqToHom, mul_one] at h1
    · have h' : w.rotate (n + 1) = t ++ [a] := by
        rw [← List.rotate_rotate, h, List.rotate_cons_succ, List.rotate_zero]
      have h1 := congrArg val (v.2.2 n (GradedTuraevViro.wordObj (grading Γ k) c t) _
        (by rw [h']; exact List.map_append ..) (by rw [h]; rfl))
      rwa [val_rotateMultiplicity, val_comp, val_comp, val_eqToHom, val_eqToHom, mul_one,
        mul_one] at h1

theorem edgeVal_injective (c : R → Γ) (w : List (R × Bool)) :
    Function.Injective (edgeVal k c w) := fun v v' h => by
  refine Subtype.ext (funext fun n => hom_ext ?_)
  rw [val_eq_edgeVal, val_eq_edgeVal, h]

theorem edgeVal_eq_zero {c : R → Γ} {w : List (R × Bool)} (h : wordSum c w ≠ 0)
    (v : edgeSpace (grading Γ k) c w) : edgeVal k c w v = 0 := by
  refine val_eq_zero_of_ne _ fun h' => h ?_
  rw [← wordSum_rotate c w 0, ← toG_wordObj (k := k)]
  exact h'.symm

/-- The vector with scalar `1` in the space of a word of degree `0`. -/
def edgeOne (k : Type) [Field k] {c : R → Γ} {w : List (R × Bool)} (h : wordSum c w = 0) :
    edgeSpace (grading Γ k) c w :=
  ⟨fun n => ofScalar (by rw [toG_wordObj, wordSum_rotate, h]; rfl) 1,
    fun n m e _ => hom_ext (by rw [val_comp, val_eqToHom]; exact mul_one _),
    fun n l B e e' => hom_ext (by
      rw [val_rotateMultiplicity, val_comp, val_comp, val_eqToHom, val_eqToHom]
      rfl)⟩

theorem edgeVal_edgeOne {c : R → Γ} {w : List (R × Bool)} (h : wordSum c w = 0) :
    edgeVal k c w (edgeOne k h) = 1 := rfl

theorem eq_smul_edgeOne {c : R → Γ} {w : List (R × Bool)} (h : wordSum c w = 0)
    (v : edgeSpace (grading Γ k) c w) : v = edgeVal k c w v • edgeOne k h :=
  edgeVal_injective c w (by rw [map_smul, edgeVal_edgeOne, smul_eq_mul, mul_one])

theorem val_wordCap (c : R → Γ) (w : List (R × Bool)) :
    val (wordCap (grading Γ k) c w) = 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h : ∀ x y z t u : k, x = 1 → y = 1 → z = 1 → t = 1 → u = 1 →
        x * (y * z) * (1 * (1 * (t * (1 * u)))) = 1 := by
      rintro _ _ _ _ _ rfl rfl rfl rfl rfl
      simp
    exact h _ _ _ _ _ (val_tensorListAppendIso_hom _ _) (val_eqToHom _)
      (val_tensorListAppendIso_hom _ _) ih (val_legCap _ _)

theorem unitScalar_eq_val (f : 𝟙_ (SkVec Γ k) ⟶ 𝟙_ (SkVec Γ k)) :
    unitScalar (SkVec Γ k) k f = val f :=
  (LinearEquiv.symm_apply_eq _).mpr (hom_ext (mul_one _).symm)

theorem edgePairing_eq (c : R → Γ) (w : List (R × Bool)) (v v') :
    edgePairing (grading Γ k) c w v v' = edgeVal k c w v * edgeVal k c _ v' := by
  have h : ∀ (w : List (R × Bool)) (v : edgeSpace (grading Γ k) c w),
      val (edgeComponent (grading Γ k) c w v) = edgeVal k c w v := fun w v =>
    (congrArg (_ * ·) (val_eqToHom _)).trans (mul_one _)
  refine (unitScalar_eq_val _).trans ?_
  rw [← h, ← h]
  simp [val_wordCap]

/-- The space of a word of degree `0` is a line. -/
def edgeEquiv {c : R → Γ} {w : List (R × Bool)} (h : wordSum c w = 0) :
    edgeSpace (grading Γ k) c w ≃ₗ[k] k :=
  LinearEquiv.ofBijective (edgeVal k c w) ⟨edgeVal_injective c w, fun t =>
    ⟨t • edgeOne k h, by rw [map_smul, edgeVal_edgeOne, smul_eq_mul, mul_one]⟩⟩

/-- Dual bases of the edge spaces. -/
def dualBases (k : Type) [Field k] (c : R → Γ) (w : List (R × Bool)) :
    EdgeDualBases (grading Γ k) c w := by
  classical
  exact if h : wordSum c w = 0 then
    have h' : wordSum c (FreeGroup.invRev w) = 0 := by rw [wordSum_invRev, h, neg_zero]
    { index := Unit
      basis := (Module.Basis.singleton Unit k).map (edgeEquiv h).symm
      dual := (Module.Basis.singleton Unit k).map (edgeEquiv h').symm
      pairing := fun i j => by
        have h1 : ∀ {w : List (R × Bool)} (h : wordSum c w = 0) (t : k),
            edgeVal k c w ((edgeEquiv h).symm t) = t := fun h => (edgeEquiv h).apply_symm_apply
        rw [edgePairing_eq, Module.Basis.map_apply, Module.Basis.map_apply, h1, h1,
          Module.Basis.singleton_apply, if_pos (Subsingleton.elim _ _), one_mul] }
  else
    have h0 : ∀ {w : List (R × Bool)}, wordSum c w ≠ 0 →
      Subsingleton (edgeSpace (grading Γ k) c w) := fun h => ⟨fun x y =>
        edgeVal_injective c _ (by rw [edgeVal_eq_zero h, edgeVal_eq_zero h])⟩
    have := h0 h
    have := h0 (w := FreeGroup.invRev w) (by rwa [wordSum_invRev, neg_ne_zero])
    { index := Empty
      basis := Module.Basis.empty _
      dual := Module.Basis.empty _
      pairing := fun i => i.elim }

variable {c : R → Γ} {w : List (R × Bool)} (D : EdgeDualBases (grading Γ k) c w)

theorem edgeVal_mul_edgeVal (i : D.index) :
    edgeVal k c w (D.basis i) * edgeVal k c _ (D.dual i) = 1 := by
  rw [← edgePairing_eq, D.pairing, if_pos rfl]

theorem isEmpty_index (h : wordSum c w ≠ 0) : IsEmpty D.index :=
  ⟨fun i => by simpa [edgeVal_eq_zero h] using edgeVal_mul_edgeVal D i⟩

theorem nonempty_unique_index (h : wordSum c w = 0) : Nonempty (Unique D.index) := by
  have h1 : Subsingleton D.index := ⟨fun i j => by
    by_contra hij
    have h2 := D.pairing i j
    rw [if_neg hij, edgePairing_eq] at h2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · have := edgeVal_mul_edgeVal D i
      rw [h3, zero_mul] at this
      exact zero_ne_one this
    · have := edgeVal_mul_edgeVal D j
      rw [h3, mul_zero] at this
      exact zero_ne_one this⟩
  have h2 : Nonempty D.index := by
    by_contra h2
    have h3 := not_nonempty_iff.mp h2
    have h4 : edgeOne k h = 0 := D.basis.repr.injective (Subsingleton.elim _ _)
    have h5 := congrArg (edgeVal k c w) h4
    rw [edgeVal_edgeOne, map_zero] at h5
    exact one_ne_zero h5
  exact ⟨⟨⟨h2.some⟩, fun _ => Subsingleton.elim _ _⟩⟩

end EdgeSpace

/-! ### The state sum -/

variable (Γ k) in
/-- The evaluation of graphs coloured by graded lines: the product of the scalars of the coupons. -/
def evaluation : RTEvaluation (SkVec Γ k) k fun X => PivotalCategory.pivot X :=
  SphericalGraph.VecGRT.vecRTEvaluation Γ k

theorem sphericalDim_eq_one (X : SkVec Γ k) : sphericalDim (k := k) X = 1 :=
  (unitScalar_eq_val _).trans (val_leftTrace _)

theorem globalDimOne_eq : globalDimOne (grading Γ k) = Nat.card Γ := by
  have := Fintype.ofFinite {i : Γ // (grading Γ k).deg i = 1}
  rw [globalDimOne, finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun i _ => by
    rw [sphericalDim_eq_one, one_pow], Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    ← Nat.card_eq_fintype_card]
  exact congrArg _ (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl))

/-- The vector with all scalars `1` in the space of a colouring of degree `0` around each vertex. -/
def ones (k : Type) [Field k] {S : SurfaceSkeleton Unit} {c : S.Line → Γ}
    (h : ∀ β, wordSum c (S.word β) = 0) : boundarySpace (grading Γ k) S c :=
  ⨂ₜ[k] β, edgeOne k (h β)

theorem tprod_eq_smul_ones {S : SurfaceSkeleton Unit} {c : S.Line → Γ}
    (h : ∀ β, wordSum c (S.word β) = 0) (v : ∀ β, edgeSpace (grading Γ k) c (S.word β)) :
    (⨂ₜ[k] β, v β) = (∏ᶠ β, edgeVal k _ _ (v β)) • ones k h := by
  have := Fintype.ofFinite S.Vertex
  rw [finprod_eq_prod_of_fintype, ones, ← MultilinearMap.map_smul_univ]
  exact congrArg _ (funext fun β => eq_smul_edgeOne (h β) (v β))

theorem exists_eq_smul_ones {S : SurfaceSkeleton Unit} {c : S.Line → Γ}
    (h : ∀ β, wordSum c (S.word β) = 0) (x : boundarySpace (grading Γ k) S c) :
    ∃ t : k, x = t • ones k h := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r v => exact ⟨r * _, by rw [tprod_eq_smul_ones h, smul_smul]⟩
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    exact ⟨s + t, by rw [hs, ht, add_smul]⟩

theorem ones_ne_zero {S : SurfaceSkeleton Unit} {c : S.Line → Γ}
    (h : ∀ β, wordSum c (S.word β) = 0) : ones k h ≠ 0 := fun h0 => by
  have := Fintype.ofFinite S.Vertex
  have h1 := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k S.Vertex k).compLinearMap
    fun β => edgeVal k c (S.word β))) h0
  rw [ones, PiTensorProduct.lift.tprod, map_zero] at h1
  refine one_ne_zero ((Finset.prod_eq_one fun β _ => ?_).symm.trans h1)
  exact edgeVal_edgeOne (h β)

variable {S₀ S₁ : SurfaceSkeleton Unit} {R : Type} [Finite R] (D : StateSumDatum S₀ S₁ R)

section Amplitude

variable {c : R → Γ} {c₀ : S₀.Line → Γ} {c₁ : S₁.Line → Γ} (h₀ : c ∘ D.bd₀ = c₀)
  (h₁ : c ∘ D.bd₁ = c₁) (db : ∀ e, EdgeDualBases (grading Γ k) c (D.edgeWord e))
  (d₀ : ∀ β, EdgeDualBases (grading Γ k) c₀ (S₀.word β))
  (d₁ : ∀ β, EdgeDualBases (grading Γ k) c₁ (S₁.word β))

/-- The scalars of the coupons. -/
def couponScalar (α : ∀ e, (db e).index) (α₀ : ∀ β, (d₀ β).index) (α₁ : ∀ β, (d₁ β).index) :
    D.IEdge × Bool ⊕ S₀.Vertex ⊕ S₁.Vertex → k
  | .inl (e, true) => edgeVal k _ _ ((db e).basis (α e))
  | .inl (e, false) => edgeVal k _ _ ((db e).dual (α e))
  | .inr (.inl β) => edgeVal k _ _ ((d₀ β).basis (α₀ β))
  | .inr (.inr β) => edgeVal k _ _ ((d₁ β).dual (α₁ β))

theorem val_coupon (α α₀ α₁) (x) : val (D.coupon (grading Γ k) c h₀ h₁ db d₀ d₁ α α₀ α₁ x) =
    couponScalar D db d₀ d₁ α α₀ α₁ x := by
  obtain ⟨e, _ | _⟩ | β | β := x <;>
    exact (congrArg (_ * ·) (val_eqToHom _)).trans (mul_one _)

theorem prod_vertexVector (α α₀ α₁) :
    ∏ᶠ ν, vertexVector (evaluation Γ k) (D.graph ν) (D.coloring (grading Γ k) c ν)
      (fun d hd => cast (congrArg (fun s : (Σ ν, {d // D.isStart ν d}) => MultiplicitySpace
          ((D.graph s.1).signedColors (D.coloring (grading Γ k) c s.1).color s.2.1))
        (D.site.apply_symm_apply ⟨ν, d, hd⟩))
        (D.coupon (grading Γ k) c h₀ h₁ db d₀ d₁ α α₀ α₁ (D.site.symm ⟨ν, d, hd⟩))) =
      ∏ᶠ x, couponScalar D db d₀ d₁ α α₀ α₁ x := by
  classical
  have := Fintype.ofFinite D.Vert
  have := fun ν => Fintype.ofFinite (D.Dart ν)
  have := Fintype.ofFinite D.IEdge
  have := Fintype.ofFinite S₀.Vertex
  have := Fintype.ofFinite S₁.Vertex
  let φ : ∀ ν, (D.graph ν).Coupons (D.coloring (grading Γ k) c ν) := fun ν d hd =>
    cast (congrArg (fun s : (Σ ν, {d // D.isStart ν d}) => MultiplicitySpace
        ((D.graph s.1).signedColors (D.coloring (grading Γ k) c s.1).color s.2.1))
      (D.site.apply_symm_apply ⟨ν, d, hd⟩))
      (D.coupon (grading Γ k) c h₀ h₁ db d₀ d₁ α α₀ α₁ (D.site.symm ⟨ν, d, hd⟩))
  have hφ : ∀ (s : Σ ν, {d // D.isStart ν d}), val (φ s.1 s.2.1 s.2.2) =
      couponScalar D db d₀ d₁ α α₀ α₁ (D.site.symm s) := fun s =>
    (val_cast (fun s : (Σ ν, {d // D.isStart ν d}) =>
      (D.graph s.1).signedColors (D.coloring (grading Γ k) c s.1).color s.2.1)
      (D.site.apply_symm_apply s) _).trans (val_coupon D h₀ h₁ db d₀ d₁ α α₀ α₁ _)
  have h : ∀ ν, vertexVector (evaluation Γ k) (D.graph ν) (D.coloring (grading Γ k) c ν)
      (φ ν) = ∏ d, SphericalGraph.VecGRT.couponValue k (D.graph ν)
        (D.coloring (grading Γ k) c ν) (φ ν) d := fun ν =>
    (unitScalar_eq_val _).trans (finprod_eq_prod_of_fintype _)
  refine (finprod_congr h).trans ?_
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  refine (Fintype.prod_sigma' _).symm.trans (Fintype.prod_of_injective
    (fun x => ⟨(D.site x).1, (D.site x).2.1⟩) (fun x y hxy => D.site.injective ?_) _ _ ?_ ?_).symm
  · obtain ⟨h₁, h₂⟩ := Sigma.mk.inj hxy
    exact Sigma.ext h₁ ((Subtype.heq_iff_coe_heq (by rw [h₁]) (by rw [h₁])).mpr h₂)
  · rintro ⟨ν, d⟩ hd
    exact dif_neg fun hs => hd ⟨D.site.symm ⟨ν, d, hs⟩,
      congrArg (fun s : (Σ ν, {d // D.isStart ν d}) => (⟨s.1, s.2.1⟩ : Σ ν, D.Dart ν))
        (D.site.apply_symm_apply ⟨ν, d, hs⟩)⟩
  · intro x
    rw [SphericalGraph.VecGRT.couponValue_of_isStart (φ (D.site x).1) (D.site x).2.2, hφ,
      D.site.symm_apply_apply]

theorem prod_couponScalar (α α₀ α₁) : ∏ᶠ x, couponScalar D db d₀ d₁ α α₀ α₁ x =
    (∏ᶠ β, edgeVal k _ _ ((d₀ β).basis (α₀ β))) * ∏ᶠ β, edgeVal k _ _ ((d₁ β).dual (α₁ β)) := by
  have := Fintype.ofFinite D.IEdge
  have := Fintype.ofFinite S₀.Vertex
  have := Fintype.ofFinite S₁.Vertex
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type]
  refine (congrArg (· * _) (Finset.prod_eq_one fun e _ => ?_)).trans (one_mul _)
  rw [Fintype.prod_bool]
  exact edgeVal_mul_edgeVal (db e) (α e)

theorem amplitude_eq (h : ∀ e, wordSum c (D.edgeWord e) = 0) (α₀ α₁) :
    D.amplitude (grading Γ k) (evaluation Γ k) c h₀ h₁ db d₀ d₁ α₀ α₁ =
      (∏ᶠ β, edgeVal k _ _ ((d₀ β).basis (α₀ β))) * ∏ᶠ β, edgeVal k _ _ ((d₁ β).dual (α₁ β)) := by
  have u := fun e => (nonempty_unique_index (db e) (h e)).some
  rw [StateSumDatum.amplitude, finsum_unique, prod_vertexVector, prod_couponScalar]

theorem amplitude_eq_zero {e} (h : wordSum c (D.edgeWord e) ≠ 0) (α₀ α₁) :
    D.amplitude (grading Γ k) (evaluation Γ k) c h₀ h₁ db d₀ d₁ α₀ α₁ = 0 := by
  have := isEmpty_index (db e) h
  have : IsEmpty (∀ e, (db e).index) := ⟨fun α => this.elim (α e)⟩
  exact finsum_of_isEmpty _

end Amplitude

/-- The number of colourings of a bordism that extend colourings of its ends and sum to zero around
each interior edge. -/
def extensionCount (c₀ : S₀.Line → Γ) (c₁ : S₁.Line → Γ) : ℕ :=
  Nat.card {c : R → Γ // (c ∘ D.bd₀ = c₀ ∧ c ∘ D.bd₁ = c₁) ∧ ∀ e, wordSum c (D.edgeWord e) = 0}

section ColoredMap

variable (c₀ : labelColoring (grading Γ k) S₀.label) (c₁ : labelColoring (grading Γ k) S₁.label)
  (db : ∀ c : R → Γ, ∀ e, EdgeDualBases (grading Γ k) c (D.edgeWord e))
  (d₀ : ∀ β, EdgeDualBases (grading Γ k) c₀.1 (S₀.word β))
  (d₁ : ∀ β, EdgeDualBases (grading Γ k) c₁.1 (S₁.word β))

theorem stateSum_basis (α₀ : ∀ β, (d₀ β).index) (α₁ : ∀ β, (d₁ β).index) :
    D.stateSum (grading Γ k) (evaluation Γ k) c₀ c₁ db d₀ d₁
      ((⨂ₜ[k] β, (d₀ β).basis (α₀ β)) ⊗ₜ (⨂ₜ[k] β, (d₁ β).dual (α₁ β))) =
    (Nat.card Γ : k) ^ (-(D.bulk : ℤ)) * (extensionCount D c₀.1 c₁.1 *
      ((∏ᶠ β, edgeVal k _ _ ((d₀ β).basis (α₀ β))) *
        ∏ᶠ β, edgeVal k _ _ ((d₁ β).dual (α₁ β)))) := by
  classical
  rw [StateSumDatum.stateSum]
  have h : (⨂ₜ[k] β, (d₀ β).basis (α₀ β)) ⊗ₜ[k] (⨂ₜ[k] β, (d₁ β).dual (α₁ β)) =
    ((Basis.piTensorProduct fun β => (d₀ β).basis).tensorProduct
      (Basis.piTensorProduct fun β => (d₁ β).dual)) (α₀, α₁) := by
    rw [Module.Basis.tensorProduct_apply, Basis.piTensorProduct_apply, Basis.piTensorProduct_apply]
  rw [h, Module.Basis.constr_basis, globalDimOne_eq]
  refine congrArg _ ?_
  let T := {c : R → Γ // (∀ r, (grading Γ k).deg (c r) = D.label r) ∧
    c ∘ D.bd₀ = c₀.1 ∧ c ∘ D.bd₁ = c₁.1}
  have := Fintype.ofFinite T
  have h1 : ∀ c : T, (∏ᶠ r, sphericalDim (k := k) ((grading Γ k).obj (c.1 r)) ^ D.euler r) *
      D.amplitude (grading Γ k) (evaluation Γ k) c.1 c.2.2.1 c.2.2.2 (db c.1) d₀ d₁ α₀ α₁ =
      if ∀ e, wordSum c.1 (D.edgeWord e) = 0 then (∏ᶠ β, edgeVal k _ _ ((d₀ β).basis (α₀ β))) *
        ∏ᶠ β, edgeVal k _ _ ((d₁ β).dual (α₁ β)) else 0 := fun c => by
    rw [finprod_congr fun r => by rw [sphericalDim_eq_one, one_zpow], finprod_one, one_mul]
    split_ifs with h2
    · exact amplitude_eq D c.2.2.1 c.2.2.2 (db c.1) d₀ d₁ h2 α₀ α₁
    · obtain ⟨e, he⟩ := not_forall.mp h2
      exact amplitude_eq_zero D c.2.2.1 c.2.2.2 (db c.1) d₀ d₁ he α₀ α₁
  refine (finsum_congr h1).trans ?_
  rw [finsum_eq_sum_of_fintype, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine congrArg (fun n : ℕ => (n : k) * _) (Nat.card_congr ?_)
  exact ⟨fun c => ⟨c.1.1, c.1.2.2, c.2⟩, fun c => ⟨⟨c.1, fun _ => rfl, c.2.1⟩, c.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩

theorem coloredMap_basis (α₀ : ∀ β, (d₀ β).index) :
    D.coloredMap (grading Γ k) (evaluation Γ k) c₀ c₁ db d₀ d₁
      (⨂ₜ[k] β, (d₀ β).basis (α₀ β)) = (Nat.card Γ : k) ^ S₁.faces • ∑ᶠ α₁ : (∀ β, (d₁ β).index),
        ((Nat.card Γ : k) ^ (-(D.bulk : ℤ)) * (extensionCount D c₀.1 c₁.1 *
          ((∏ᶠ β, edgeVal k _ _ ((d₀ β).basis (α₀ β))) *
            ∏ᶠ β, edgeVal k _ _ ((d₁ β).dual (α₁ β))))) • ⨂ₜ[k] β, (d₁ β).basis (α₁ β) := by
  rw [StateSumDatum.coloredMap, ← Basis.piTensorProduct_apply, Module.Basis.constr_basis,
    globalDimOne_eq, finprod_congr fun e => sphericalDim_eq_one _, finprod_one, div_one]
  exact congrArg _ (finsum_congr fun α₁ => by rw [stateSum_basis])

/-- The map of a bordism, between the lines of two colourings of its ends, counts the colourings in
between. -/
theorem coloredMap_ones (h₀ : ∀ β, wordSum c₀.1 (S₀.word β) = 0)
    (h₁ : ∀ β, wordSum c₁.1 (S₁.word β) = 0) :
    D.coloredMap (grading Γ k) (evaluation Γ k) c₀ c₁ db d₀ d₁ (ones k h₀) =
      ((Nat.card Γ : k) ^ S₁.faces * (Nat.card Γ : k) ^ (-(D.bulk : ℤ)) *
        extensionCount D c₀.1 c₁.1) • ones k h₁ := by
  have u₀ := fun β => (nonempty_unique_index (d₀ β) (h₀ β)).some
  have u₁ := fun β => (nonempty_unique_index (d₁ β) (h₁ β)).some
  have := Fintype.ofFinite S₀.Vertex
  have := Fintype.ofFinite S₁.Vertex
  let α₀ : ∀ β, (d₀ β).index := default
  have hs : ∏ᶠ β, edgeVal k _ _ ((d₀ β).basis (α₀ β)) ≠ 0 := by
    rw [finprod_eq_prod_of_fintype]
    exact Finset.prod_ne_zero_iff.mpr fun β _ => left_ne_zero_of_mul_eq_one
      (edgeVal_mul_edgeVal (d₀ β) (α₀ β))
  have h := coloredMap_basis D c₀ c₁ db d₀ d₁ α₀
  rw [finsum_unique, tprod_eq_smul_ones h₀, tprod_eq_smul_ones h₁, map_smul] at h
  refine smul_right_injective _ hs (h.trans ?_)
  have h1 : (∏ᶠ β, edgeVal k _ _ ((d₁ β).dual ((default : ∀ β, (d₁ β).index) β))) *
      ∏ᶠ β, edgeVal k _ _ ((d₁ β).basis ((default : ∀ β, (d₁ β).index) β)) = 1 := by
    rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun β _ => (mul_comm _ _).trans (edgeVal_mul_edgeVal (d₁ β) _)
  simp only [smul_smul]
  congr 1
  linear_combination ((Nat.card Γ : k) ^ S₁.faces * (Nat.card Γ : k) ^ (-(D.bulk : ℤ)) *
    extensionCount D c₀.1 c₁.1 * ∏ᶠ β, edgeVal k _ _ ((d₀ β).basis (α₀ β))) * h1

end ColoredMap

open scoped Classical in
theorem linearMap_lof (db : ∀ c : R → Γ, ∀ e, EdgeDualBases (grading Γ k) c (D.edgeWord e))
    (d₀ : ∀ c : labelColoring (grading Γ k) S₀.label, ∀ β,
      EdgeDualBases (grading Γ k) c.1 (S₀.word β))
    (d₁ : ∀ c : labelColoring (grading Γ k) S₁.label, ∀ β,
      EdgeDualBases (grading Γ k) c.1 (S₁.word β))
    (c₀ : labelColoring (grading Γ k) S₀.label) (x : boundarySpace (grading Γ k) S₀ c₀.1) :
    D.linearMap (grading Γ k) (evaluation Γ k) db d₀ d₁ (DirectSum.lof k _ (fun c :
      labelColoring (grading Γ k) S₀.label => boundarySpace (grading Γ k) S₀ c.1) c₀ x) =
        ∑ᶠ c₁, DirectSum.lof k _ (fun c : labelColoring (grading Γ k) S₁.label =>
          boundarySpace (grading Γ k) S₁ c.1) c₁
            (D.coloredMap (grading Γ k) (evaluation Γ k) c₀ c₁ db (d₀ c₀) (d₁ c₁) x) := by
  have := Fintype.ofFinite (labelColoring (grading Γ k) S₀.label)
  have := Fintype.ofFinite (labelColoring (grading Γ k) S₁.label)
  rw [StateSumDatum.linearMap, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    LinearMap.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single c₀]
  · refine Finset.sum_congr rfl fun c₁ _ => ?_
    simp only [LinearMap.comp_apply, DirectSum.component.lof_self]
  · intro c _ hc
    refine Finset.sum_eq_zero fun c₁ _ => ?_
    simp only [LinearMap.comp_apply, DirectSum.component.of, dif_neg hc.symm, map_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

end GradedTuraevViro.GradedLines
