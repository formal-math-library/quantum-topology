/-
Tests for the surgery HQFT with gluing anomaly.
-/
import Canon.DefectTQFT.HQFT.ExtendedHQFT.Sanity
import Canon.DefectTQFT.HQFT.Surgery.Theory
import Canon.DefectTQFT.HQFT.Surgery.Theory.Bordism.Sanity
import Canon.FurtherTheory.GraphHQFT.AnomalyFree.Sanity
import Canon.Lemmas.Bordism.ExtendedThreeManifold
import Canon.Lemmas.FurtherTheory.GraphHQFT.AnomalyFreeTheory
import Canon.Lemmas.FurtherTheory.GraphHQFT.BareComposite
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmptyGraph
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmptySurface
import Canon.Lemmas.FurtherTheory.GraphHQFT.KinkPresentation
import Canon.Lemmas.FurtherTheory.GraphHQFT.LoopPresentation
import Canon.Lemmas.FurtherTheory.GraphHQFT.SpherePresentation
import Canon.Lemmas.FurtherTheory.GraphHQFT.UnknotValue
import Canon.Lemmas.HQFT.VacuumHQFT
import Canon.Lemmas.FurtherNotions.GraphHQFT.ExtendedUniqueness
import Canon.Lemmas.ShortProofs.SurgeryInvariant.TernaryLines

/-!
# Tests for the surgery HQFT with gluing anomaly

* The formula: the sphere of weight `n` has the value `δⁿ D⁻¹`, drawn without link and drawn as
  surgery on the kink, an unknot of framing and signature `-1`; for the lines of order three and
  `D = √3` this is `iⁿ / √3`.  A round loop in the sphere multiplies the value by the trace of its
  colour, and the product of a circle and a sphere has the value `δⁿ`.  In an anomaly free category
  with its canonical rank the formula is the one without anomaly; the other square root of the
  dimension changes it by a sign.
* Extended graphs: every weighted cobordism glues to every graph that fills its incoming surface,
  any two graphs have a disjoint union, and the weights of spheres and empty manifolds add in both.
* The theory: the graphs in closed manifolds have numbers, which are the values of the theory when
  there is no graph and those of the formula when there is a presentation.  So the sphere of weight
  `n` goes to `δⁿ D⁻¹` and the empty manifold of weight `n` to `δⁿ`.  All operators are determined
  by the gluing of graphs.  If all graphs have presentations, then the theory is unique up to
  isomorphism, and every theory isomorphic to it is one.
* The notion back: the surgery theories that forget the extension data are the surgery HQFTs of
  anomaly free categories, for the canonical rank.
* Non-examples: the vacuum theory, the theory with all values one, any theory without a rank, and any
  theory over two points.
* That a theory with `δ ≠ 1` exists is the theorem of the surgery construction, so the tests only
  derive consequences of being one.
-/

noncomputable section

namespace DefectTQFT.SurgeryTheorySanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat PivotalCategoryB HQFT
open AlgebraicTopology FurtherTheory FurtherTheory.GraphHQFT ExtendedHQFTSanity ExtendedXSurface
open ExtendedColouredXGraph (signature IsUnion)
open scoped TensorProduct Manifold ContDiff

universe w w' v' v u

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-! ### The formula -/

section Formula

/-- **Value.**  A link without components has signature zero. -/
theorem signature_of_isEmpty {P : GGraph X x} (Q : SurgeryPresentation P)
    (h : IsEmpty (Fin Q.components)) : signature Q = 0 :=
  Matrix.signature_of_isEmpty _

/-- **Value.**  The signature of a link with one component is the sign of its framing. -/
theorem signature_of_framing {P : GGraph X x} (Q : SurgeryPresentation P)
    (hm : Q.components = 1) (c : Fin Q.components) :
    signature Q = ((Q.tube.corePair c).sphereLinkingNumber 0 1).sign := by
  have : Subsingleton (Fin Q.components) := hm ▸ inferInstanceAs (Subsingleton (Fin 1))
  exact (Matrix.signature_map_intCast_of_subsingleton _ c).trans (congrArg Int.sign (if_pos rfl))

theorem signature_eq_sign {P : GGraph X x} (Q : PlainPresentation φ P) (hm : Q.components = 1)
    {c : Fin Q.components} {f : ℤ} (h : (Q.tube.corePair c).sphereLinkingNumber 0 1 = f) :
    signature Q.toSurgeryPresentation = f.sign :=
  (signature_of_framing Q.toSurgeryPresentation hm c).trans (congrArg Int.sign h)

/-- **Value.**  The closure of one strand, an unknot with framing `0`, has signature `0`. -/
theorem signature_unknot :
    signature (PlainPresentation.unknot φ (x := x)).toSurgeryPresentation = 0 :=
  signature_eq_sign _ rfl (sphereLinkingNumber_unknot φ (0 : Fin 1))

/-- **Value.**  The kink, an unknot with framing `-1`, has signature `-1`. -/
theorem signature_kink : signature (PlainPresentation.kink φ (x := x)).toSurgeryPresentation = -1 :=
  signature_eq_sign _ rfl (sphereLinkingNumber_kink φ (0 : Fin 1))

/-- The empty surface as an end without points of a coloured graph. -/
def emptyEnd (P : ColouredXGraph S φ) {o : Bool} (h : IsEmpty (endSurface P.space o).M) :
    (ColouredSurface.ofXManifold S φ (Model.emptyX X x 2)).EndIso P o where
  toDiffeomorph :=
    have : IsEmpty (ColouredSurface.ofXManifold S φ (Model.emptyX X x 2)).M :=
      inferInstanceAs (IsEmpty (Model.emptyX X x 2).M)
    ⟨Equiv.equivOfIsEmpty _ _, fun m => m.elim, fun m => (h.false m).elim⟩
  isPreserving m := m.elim
  image_basepoints := Set.ext fun m => (h.false m).elim
  mem_marks m := m.elim
  tip a := a.2.elim
  apply_mark a := a.2.elim
  direction_eq a := a.2.elim
  sign_eq a := a.2.elim
  mapClass_eq := ⟨⟨_, rfl⟩, P.mapClass.exists_rep.elim fun g hg => ⟨⟨g, hg⟩, fun m => m.1.elim⟩⟩
  colourIso {_ _ a} := a.2.elim
  colourIso_comp {_ _ a} := a.2.elim

/-- A coloured graph in a closed manifold, with a weight. -/
def closed (P : ColouredXGraph S φ) (h₀ : IsEmpty P.space.base₀.M) (h₁ : IsEmpty P.space.base₁.M)
    (n : ℤ) : (empty X x).Filling S φ where
  toColouredXGraph := P
  source := emptyEnd P h₀
  target := emptyEnd P h₁
  weight := n

variable (S φ) in
/-- A closed weighted cobordism as an extended graph with no strata. -/
def bare (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
    (h₁ : IsEmpty W.toXCobordism.xBase₁.M) : (empty X x).Filling S φ :=
  closed (.ofXCobordism S φ W.toXCobordism) h₀ h₁ W.weight

theorem toCobordism_bare (W : WeightedXCobordism X x) (h₀ h₁) :
    (bare S φ W h₀ h₁).toCobordism = .ofXCobordism S φ W.toXCobordism
      (FieldTheoryResults.SurgeryHQFT.emptyHomeo _ _ isEmpty_empty h₀)
      (FieldTheoryResults.SurgeryHQFT.emptyHomeo _ _ isEmpty_empty h₁) :=
  congrArg₂ (ColouredCobordism.mk _)
    (ColouredSurface.EndIso.eq_of_toDiffeomorph_eq (Diffeomorph.ext fun m => m.elim))
    (ColouredSurface.EndIso.eq_of_toDiffeomorph_eq (Diffeomorph.ext fun m => m.elim))

theorem isUpright_bare (W : WeightedXCobordism X x) (h₀ h₁) :
    (bare S φ W h₀ h₁).graph.IsUpright :=
  isUpright_ofXCobordism _

variable (S φ) in
/-- The 3-sphere of weight `n` with the constant map. -/
abbrev sphere (n : ℤ) : (empty X x).Filling S φ :=
  bare S φ (.sphere x n) inferInstance inferInstance

variable [PivotalCategoryB C] (hS : S.IsGModular) {D : k} (hD : IsNeutralRank S D) {N : G → ℕ}
  {J : ∀ a, Fin (N a) → C} (hJ : S.grading.IsRepresentativeSet k N J)

variable (D) in
/-- The anomaly `δ = D / Δ₋`. -/
def anomaly : k :=
  D / neutralGaussSum S (J 1) (hJ.mem 1) false

/-- **Value.**  The sphere of weight `n`, drawn without link, has the value `δⁿ D⁻¹`. -/
theorem surgeryValue_sphere (n : ℤ) :
    (sphere S φ (x := x) n).surgeryValue _ (PlainPresentation.sphere φ).drawing hS ⟨D, hD⟩ hJ =
      anomaly D hJ ^ n * D⁻¹ := by
  refine congrArg₂ (· * ·) (congrArg (_ ^ ·) ((congrArg (n - ·)
    (signature_of_isEmpty _ (inferInstanceAs (IsEmpty (Fin 0))))).trans (sub_zero n))) ?_
  exact (congrArg₂ (· * ·) (zpow_neg_one D) (colourSum_sphere φ _ hJ)).trans (mul_one _)

/-- **Value.**  Drawn as surgery on the kink, the sphere of weight `n` has the value
`δ ^ (n + 1) D⁻² Δ₋ = δⁿ D⁻¹`, that of the drawing without link. -/
theorem surgeryValue_kink (h0 : D ≠ 0) (hΔ : neutralGaussSum S (J 1) (hJ.mem 1) false ≠ 0)
    (n : ℤ) :
    (sphere S φ (x := x) n).surgeryValue _ (PlainPresentation.kink φ).drawing hS ⟨D, hD⟩ hJ =
      anomaly D hJ ^ n * D⁻¹ := by
  unfold anomaly
  refine (congrArg₂ (· * ·) (congrArg (_ ^ ·) (congrArg (n - ·) signature_kink))
    (congrArg (_ * ·) (colourSum_kink φ _ hJ))).trans ?_
  change _ * (D ^ (-(1 : ℤ) - 1) * _) = _
  rw [sub_neg_eq_add, zpow_add_one₀ (div_ne_zero h0 hΔ)]
  generalize neutralGaussSum S (J 1) (hJ.mem 1) false = z at hΔ
  rw [show (-(1 : ℤ) - 1) = -2 by norm_num, mul_assoc]
  refine congrArg (_ * ·) ?_
  field_simp

/-- **Value.**  Surgery on the unknot with framing `0` gives the product of a circle and a sphere,
which at weight `n` has the value `δⁿ D⁻² ∑ dim² = δⁿ`. -/
theorem surgeryValue_unknot (h0 : D ≠ 0) (h₀ h₁) (n : ℤ) :
    (closed (.ofXCobordism S φ (unknotCobordism x)) h₀ h₁ n).surgeryValue _
        (PlainPresentation.unknot φ).drawing hS ⟨D, hD⟩ hJ = anomaly D hJ ^ n := by
  unfold anomaly
  refine (congrArg₂ (· * ·) (congrArg (_ ^ ·) ((congrArg (n - ·) signature_unknot).trans
    (sub_zero n))) (congrArg (_ * ·) ((colourSum_unknot φ _ hJ).trans
      ((isNeutralRank_iff_sum_sq hS.2.1 S D).1 hD _ _
        (hJ.isRepresentativeSimples 1)).symm))).trans ?_
  change _ * (D ^ (-(1 : ℤ) - 1) * _) = _
  rw [show (-(1 : ℤ) - 1) = -2 by norm_num, zpow_neg, zpow_ofNat,
    inv_mul_cancel₀ (pow_ne_zero 2 h0), mul_one]

/-- **Value.**  The sphere of weight `n` with the round loop over a loop `p` in the target, coloured
by an endomorphism `f` of an object in the degree of `p`, has the value `δⁿ D⁻¹ tr(f)`. -/
theorem surgeryValue_roundLoop (p : Path x x) {V : C}
    (hV : S.grading.component (φ (FundamentalGroup.Concat.mk p)) V) (f : V ⟶ V) (h₀ h₁) (n : ℤ) :
    (closed (roundLoop.coloured p φ S hV f) h₀ h₁ n).surgeryValue _
        (roundLoop.plainPresentation p φ).drawing hS ⟨D, hD⟩ hJ =
      anomaly D hJ ^ n * (D⁻¹ * scalarTrace k f) := by
  have hi : IsEmpty (Fin (roundLoop.plainPresentation p φ).toSurgeryPresentation.components) :=
    inferInstanceAs (IsEmpty (Fin 0))
  refine congrArg₂ (· * ·) (congrArg (_ ^ ·)
    ((congrArg (n - ·) (signature_of_isEmpty _ hi)).trans (sub_zero n))) ?_
  exact congrArg₂ (· * ·) (zpow_neg_one D) ((SurgeryPresentation.colourSum_of_isEmpty
    (P := roundLoop.coloured p φ S hV f) _ _ hJ hi).trans
      (roundLoop.endScalar_graphValue p φ S hV f _ _ _))

/-- **The correction term.**  For a weight equal to the signature of the link the formula gives
`D ^ (-m - 1)` times the sum over the colours. -/
theorem surgeryValue_of_weight_eq (P : (empty X x).Filling S φ)
    (Q : SurgeryPresentation P.toXGraph) (T : Q.Drawing φ) (h : signature Q = P.weight) :
    P.surgeryValue Q T hS ⟨D, hD⟩ hJ =
      D ^ (-(Q.components : ℤ) - 1) * Q.colourSum T hS.2.2.1 hJ := by
  rw [ExtendedColouredXGraph.surgeryValue, h, sub_self, zpow_zero, one_mul]

/-- **The notion back.**  In an anomaly free category with its canonical rank `Δ` no weight enters,
and the formula is the one without anomaly, `Δ ^ (-m - 1)` times the sum over the colours. -/
theorem surgeryValue_canonicalRank (hF : IsAnomalyFree S) (h0 : hF.canonicalRank ≠ 0)
    (hD : IsNeutralRank S hF.canonicalRank) (P : (empty X x).Filling S φ)
    (Q : SurgeryPresentation P.toXGraph) (T : Q.Drawing φ) :
    P.surgeryValue Q T hS ⟨hF.canonicalRank, hD⟩ hJ = Q.value T hF hJ :=
  surgeryValue_eq Q T hS hF h0 hD hJ

omit hS in
/-- **The notion back**, with nothing assumed over an algebraically closed field: the canonical rank
`Δ` of an anomaly free category is one of the two ranks, and for it the formula gives
`Δ ^ (-m - 1)` times the sum over the colours, whatever the weight is. -/
theorem exists_surgeryValue_eq_value [IsAlgClosed k] [HasFiniteBiproducts C]
    (hF : IsAnomalyFree S) (P : (empty X x).Filling S φ) (Q : SurgeryPresentation P.toXGraph)
    (T : Q.Drawing φ) : ∃ hD : IsNeutralRank S hF.canonicalRank,
      P.surgeryValue Q T hF.isModularGraded.isGModular ⟨hF.canonicalRank, hD⟩ hJ =
        Q.value T hF hJ := by
  have hC := hF.isModularGraded.isGModular
  have hD : IsNeutralRank S hF.canonicalRank := (isNeutralRank_iff_sum_sq hC.2.1 S _).2
    fun _ _ hI => (AnomalyFreeSanity.canonicalRank_sq hF hI).1
  exact ⟨hD, surgeryValue_canonicalRank hC hJ hF
    (AnomalyFreeSanity.canonicalRank_sq hF (hJ.isRepresentativeSimples 1)).2 hD P Q T⟩

/-- **The rank is a choice.**  With `D` also `-D` is a rank, and it gives the value
`(-1) ^ (n - σ - m - 1)` times that of `D`: the square root is a datum of the theory. -/
theorem exists_surgeryValue_neg (P : (empty X x).Filling S φ) (Q : SurgeryPresentation P.toXGraph)
    (T : Q.Drawing φ) : ∃ hD' : IsNeutralRank S (-D),
      P.surgeryValue Q T hS ⟨-D, hD'⟩ hJ =
        (-1) ^ (P.weight - signature Q + (-(Q.components : ℤ) - 1)) *
          P.surgeryValue Q T hS ⟨D, hD⟩ hJ := by
  have key (a z : k) (m n : ℤ) : (-D / a) ^ m * ((-D) ^ n * z) =
      (-1) ^ (m + n) * ((D / a) ^ m * (D ^ n * z)) := by
    rw [neg_div, ← neg_one_mul (D / a), ← neg_one_mul D, mul_zpow, mul_zpow,
      zpow_add₀ (neg_ne_zero.2 one_ne_zero)]
    ring
  exact ⟨fun N I hI => (neg_sq D).trans (hD N I hI), key _ _ _ _⟩

end Formula

/-! ### Gluing and disjoint unions -/

section Graphs

/-- A coloured cobordism from an empty surface is its union with one in the empty manifold. -/
theorem nonempty_disjointUnion_empty {L N N' : XManifold.{0} X x 2} (hL : IsEmpty L.M)
    (h : IsEmpty N'.M) (P : ColouredCobordism (.ofXManifold S φ L) (.ofXManifold S φ N))
    (hP : P.graph.IsUpright) (P' : ColouredCobordism (.ofXManifold S φ L) (.ofXManifold S φ N'))
    (hW : IsEmpty P'.space.W) (U₀) : Nonempty (ColouredCobordism.DisjointUnion U₀
      (.ofXManifold (FieldTheoryResults.HQFTUnique.unionEmptyRight N N' h)) P P' P) := by
  have hP' : P'.graph.IsUpright :=
    ⟨fun r => hW.elim (P'.graph.arc r 0), fun c => hW.elim (P'.graph.coupon c 0)⟩
  obtain ⟨D⟩ := (P.filling hL hP).nonempty_joined_of_isEmpty (P'.filling hL hP') h hW
  have D' := D.disjointUnion hL hL hL U₀
  rw [P.cobordism_filling hL hP, P'.cobordism_filling hL hP'] at D'
  exact ⟨D'⟩

/-- **Example.**  Every weighted cobordism glues to every extended graph that fills its incoming
surface, and gives a graph of one weight. -/
theorem exists_isComposite (W : WeightedXCobordism X x) (P : W.base₀.Filling S φ)
    (hP : P.graph.IsUpright) : ∃ Q : W.base₁.Filling S φ, Q.graph.IsUpright ∧
      P.IsComposite (.ofXCobordism S φ W) Q := by
  obtain ⟨Q, hQ, h⟩ := P.toCobordism.exists_composite isEmpty_empty hP
  obtain ⟨β, hβ, -⟩ := W.isLagrangian₀
  exact ⟨⟨Q, _⟩, hQ, h, β, hβ, rfl⟩

/-- **Weights add** when a weighted cobordism is glued along the empty surface. -/
theorem isComposite_iff_of_isEmpty {W : WeightedXCobordism X x} {P : W.base₀.Filling S φ}
    {Q : W.base₁.Filling S φ} (h₀ : IsEmpty W.toXCobordism.xBase₀.M) :
    P.IsComposite (.ofXCobordism S φ W) Q ↔ Nonempty (P.toCobordism.Composite
      (.ofXCobordism S φ W.toXCobordism (.refl _) (.refl _)) Q.toCobordism) ∧
        Q.weight = P.weight + W.weight := by
  have hs : Subsingleton (singularCohomologyB ℝ W.base₀.toXManifold.M ℝ 1) :=
    subsingleton_cohomology h₀
  have h := fun h => SurgeryBordismSanity.isComposite_iff_add (P := P) (R := .ofXCobordism S φ W)
    (Q := Q) h hs
  exact ⟨fun hQ => ⟨hQ.1, (h hQ.1).1 hQ⟩, fun hQ => (h hQ.1).2 hQ.2⟩

/-- **Example.**  Any two extended graphs that fill surfaces have a disjoint union. -/
theorem exists_isUnion {M N L : ExtendedXSurface X x} (U : M.DisjointUnion N L) (P : M.Filling S φ)
    (hP : P.graph.IsUpright) (P' : N.Filling S φ) (hP' : P'.graph.IsUpright) :
    ∃ Q : L.Filling S φ, Q.graph.IsUpright ∧ IsUnion U P P' Q := by
  obtain ⟨Q, hQ, h⟩ := ColouredCobordism.exists_disjointUnion isEmpty_empty isEmpty_empty
    isEmpty_empty (.ofXManifold (FieldTheoryResults.HQFTUnique.unionEmptyRight _ _ isEmpty_empty))
    U.toDisjointUnion P.toCobordism hP P'.toCobordism hP'
  exact ⟨⟨Q, P.weight + P'.weight⟩, hQ, ⟨_, _, fun _ => rfl, fun _ => rfl, h⟩, rfl⟩

/-- **Weights add** in disjoint unions: an extended graph is its union with the empty manifold of
weight `n` when its weight is raised by `n`. -/
theorem isUnion_reweight_iff {M N : ExtendedXSurface X x} (P : M.Filling S φ)
    (hP : P.graph.IsUpright) (P₀ : N.Filling S φ) (h : IsEmpty N.toXManifold.M)
    (hW : IsEmpty P₀.space.W) (n : ℤ) :
    IsUnion (M.unionEmpty N h) P P₀ { P with weight := n } ↔ n = P.weight + P₀.weight :=
  and_iff_right ⟨.ofXManifold (FieldTheoryResults.HQFTUnique.unionEmptyRight _ _ isEmpty_empty), _,
    fun _ => rfl, fun _ => rfl,
    nonempty_disjointUnion_empty isEmpty_empty h P.toCobordism hP P₀.toCobordism hW _⟩

variable (S φ) in
/-- The empty manifold of weight `n` fills an empty surface. -/
def void (M : ExtendedXSurface X x) (h : IsEmpty M.toXManifold.M) (n : ℤ) : M.Filling S φ where
  toCobordism := .ofXCobordism S φ (WeightedXCobordism.empty x 0).toXCobordism
    (FieldTheoryResults.SurgeryHQFT.emptyHomeo _ _ isEmpty_empty inferInstance)
    (FieldTheoryResults.SurgeryHQFT.emptyHomeo _ _ h inferInstance)
  weight := n

variable (S φ) in
/-- A closed weighted cobordism with another weight fills its outgoing surface. -/
def filled (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M) (n : ℤ) :
    W.base₁.Filling S φ where
  toCobordism := .ofXCobordism S φ W.toXCobordism
    (FieldTheoryResults.SurgeryHQFT.emptyHomeo _ _ isEmpty_empty h₀) (.refl _)
  weight := n

theorem isComposite_filled_iff (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
    (m n : ℤ) : (void S φ W.base₀ h₀ m).IsComposite (.ofXCobordism S φ W) (filled S φ W h₀ n) ↔
      n = m + W.weight :=
  (isComposite_iff_of_isEmpty h₀).trans (and_iff_right
    (ColouredCobordism.nonempty_composite_ofXCobordism (emptyGluing _ W.toXCobordism
      (WeightedXCobordism.isEmpty_empty 0) h₀) (.refl _) _ _ _ _ _ _ (fun m => h₀.elim m)
        (fun m => (isEmpty_empty (X := X) (x := x)).elim m) fun _ => rfl))

variable [PivotalCategoryB C] (hS : S.IsGModular) {D : k} (hD : IsNeutralRank S D) {N : G → ℕ}
  {J : ∀ a, Fin (N a) → C} (hJ : S.grading.IsRepresentativeSet k N J)

/-- **Gluing.**  The sphere of weight `n` glued onto the empty manifold of weight `m` has the value
`δ ^ (m + n) D⁻¹`. -/
theorem exists_composite_sphere (m n : ℤ) (h₀) : ∃ l,
    (void S φ _ h₀ m).IsComposite (.ofXCobordism S φ (.sphere x n)) (filled S φ _ h₀ l) ∧
    (sphere S φ l).surgeryValue _ (PlainPresentation.sphere φ).drawing hS ⟨D, hD⟩ hJ =
      anomaly D hJ ^ (m + n) * D⁻¹ :=
  ⟨m + n, (isComposite_filled_iff _ _ m _).2 rfl, surgeryValue_sphere hS hD hJ (m + n)⟩

/-- **Disjoint union.**  The union of the sphere of weight `n` with the empty manifold of weight `m`
has the value `δ ^ (n + m) D⁻¹`. -/
theorem exists_union_sphere (m n : ℤ) : ∃ l,
    IsUnion ((empty X x).unionEmpty (empty X x) isEmpty_empty) (sphere S φ n)
      (void S φ (empty X x) isEmpty_empty m) (sphere S φ l) ∧
    (sphere S φ l).surgeryValue _ (PlainPresentation.sphere φ).drawing hS ⟨D, hD⟩ hJ =
      anomaly D hJ ^ (n + m) * D⁻¹ :=
  ⟨n + m, (isUnion_reweight_iff (sphere S φ n) (isUpright_bare _ _ _) (void S φ _ isEmpty_empty m)
    isEmpty_empty (WeightedXCobordism.isEmpty_empty 0) _).2 rfl,
    surgeryValue_sphere hS hD hJ (n + m)⟩

end Graphs

/-! ### The theory -/

section Theory

variable [PivotalCategoryB C] {D : k} {E E' : ExtendedHQFT X x k}

/-- In every theory a vector of an empty surface multiplies the vectors of a union with it. -/
theorem unitIso_smul (E : ExtendedHQFT X x k) {M N : ExtendedXSurface X x}
    (h : IsEmpty N.toXManifold.M) {a : E.space M} {b : E.space N} {y : E.space M}
    (hy : E.tensorIso (M.unionEmpty N h) y = a ⊗ₜ b) : E.unitIso N h b • a = y := by
  have hid := LinearMap.congr_fun
    (E.tensorIso_unit_right (M.unionEmpty N h) h (isoRefl x M) fun _ => rfl) y
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at hid
  rw [hy, TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul, act_isoRefl x E M] at hid
  exact hid

omit [PivotalCategoryB C] in
theorem isUpright_void (M : ExtendedXSurface X x) (h : IsEmpty M.toXManifold.M) (n : ℤ) :
    (void S φ M h n).graph.IsUpright :=
  ⟨fun r => r.elim0, fun c => c.elim0⟩

variable (S φ) in
/-- The upright extended graphs that fill an extended X-surface. -/
abbrev Upright (M : ExtendedXSurface X x) : Type _ :=
  {P : M.Filling S φ // P.graph.IsUpright}

/-- The weight of an extended graph raised by `n`. -/
def raise {M : ExtendedXSurface X x} (P : Upright S φ M) (n : ℤ) : Upright S φ M :=
  ⟨⟨P.1.toCobordism, P.1.weight + n⟩, P.2⟩

theorem isGModular (hE : IsSurgeryExtendedHQFT S D φ E) : S.IsGModular :=
  let ⟨_, hS, _⟩ := hE
  hS

theorem isNeutralRank (hE : IsSurgeryExtendedHQFT S D φ E) : IsNeutralRank S D :=
  let ⟨_, _, hD, _⟩ := hE
  hD

/-- The numbers that a surgery theory gives to the graphs in closed manifolds: without a graph they
are the values of the theory, by each presentation they are computed by the formula, and the empty
manifold of weight `n` raises the weight by `n`. -/
theorem exists_values (hE : IsSurgeryExtendedHQFT S D φ E) :
    ∃ u : Upright S φ (empty X x) → k,
      (∀ (W : WeightedXCobordism X x) (h₀ h₁),
        u ⟨bare S φ W h₀ h₁, isUpright_bare W h₀ h₁⟩ = E.value W h₀ h₁) ∧
      (∀ (P : Upright S φ (empty X x)) (Q : SurgeryPresentation P.1.toXGraph) (T : Q.Drawing φ)
        (N : G → ℕ) (J : ∀ a, Fin (N a) → C) (hJ : S.grading.IsRepresentativeSet k N J),
          u P = P.1.surgeryValue Q T (isGModular hE) ⟨D, isNeutralRank hE⟩ hJ) ∧
      ∀ (P : Upright S φ (empty X x)) (n : ℤ),
        u (raise P n) = E.value (.empty x n) inferInstance inferInstance * u P := by
  obtain ⟨-, hS, hD, v, hspan, hpush, hunion, hclosed⟩ := hE
  have key : ∀ {M N : ExtendedXSurface X x} (P₀ : N.Filling S φ) (hP₀ : P₀.graph.IsUpright)
      (h : IsEmpty N.toXManifold.M), IsEmpty P₀.space.W →
      ∀ (P : M.Filling S φ) (hP : P.graph.IsUpright), E.unitIso N h (v P₀ hP₀) • v P hP =
        v { P with weight := P.weight + P₀.weight } hP := fun {M N} P₀ hP₀ h hW P hP =>
    unitIso_smul E h (hunion (M.unionEmpty N h) P hP P₀ hP₀
      { P with weight := P.weight + P₀.weight } hP ((isUnion_reweight_iff P hP P₀ h hW _).2 rfl))
  -- the vector of the empty manifold of weight zero is one
  have hone : ∀ (N : ExtendedXSurface X x) (h : IsEmpty N.toXManifold.M),
      E.unitIso N h (v (void S φ N h 0) (isUpright_void N h 0)) = 1 := by
    intro N h
    have hk : ∀ (P : N.Filling S φ) hP, E.unitIso N h (v (void S φ N h 0) (isUpright_void N h 0)) •
        v P hP = v P hP := fun P hP => by
      have hw : ∀ j : ℤ, j = P.weight → v { P with weight := j } hP = v P hP := by
        rintro _ rfl
        rfl
      exact (key _ _ h (WeightedXCobordism.isEmpty_empty 0) P hP).trans (hw _ (add_zero P.weight))
    have hle : (⊤ : Submodule k (E.space N)) ≤ LinearMap.eqLocus
        (E.unitIso N h (v (void S φ N h 0) (isUpright_void N h 0)) • .id) .id := by
      rw [← hspan N, Submodule.span_le]
      rintro _ ⟨P, hP, rfl⟩
      exact hk P hP
    have h' : E.unitIso N h (v (void S φ N h 0) (isUpright_void N h 0)) • (E.unitIso N h).symm 1 =
      (E.unitIso N h).symm 1 := hle Submodule.mem_top
    simpa using congrArg (E.unitIso N h) h'
  have hvalue : ∀ (W : WeightedXCobordism X x) (h₀ h₁), E.unitIso (empty X x) isEmpty_empty
      (v (bare S φ W h₀ h₁) (isUpright_bare W h₀ h₁)) = E.value W h₀ h₁ := by
    intro W h₀ h₁
    have hQ₀ : (filled S φ W h₀ W.weight).graph.IsUpright := isUpright_bare W h₀ h₁
    have h : v (filled S φ W h₀ W.weight) hQ₀ =
        E.τ W (v (void S φ W.base₀ h₀ 0) (isUpright_void W.base₀ h₀ 0)) :=
      hpush W _ _ _ _ ((isComposite_filled_iff W h₀ 0 _).2 (zero_add W.weight).symm)
    have hu : IsUnion ((empty X x).unionEmpty W.base₁ h₁) (void S φ (empty X x) isEmpty_empty 0)
        (filled S φ W h₀ W.weight) (bare S φ W h₀ h₁) := by
      refine ⟨⟨.ofXManifold (FieldTheoryResults.HQFTUnique.unionEmptyRight _ _ isEmpty_empty),
        .ofXManifold ((empty X x).unionEmpty W.base₁ h₁).toDisjointUnion,
        fun _ => rfl, fun _ => rfl, ?_⟩, (zero_add W.weight).symm⟩
      refine (congrArg (fun Q => Nonempty (ColouredCobordism.DisjointUnion _ _ _ _ Q))
        (toCobordism_bare W h₀ h₁)).mpr ?_
      exact ColouredCobordism.nonempty_disjointUnion_ofXCobordism (emptyUnion _ W.toXCobordism
        (WeightedXCobordism.isEmpty_empty 0)) _ _ _ _ _ _ _ _
          (fun m => (isEmpty_empty (X := X) (x := x)).elim m)
          (fun m => (isEmpty_empty (X := X) (x := x)).elim m)
          (fun m => (isEmpty_empty (X := X) (x := x)).elim m) fun m => h₁.elim m
    have h' := congrArg (E.unitIso (empty X x) isEmpty_empty)
      (unitIso_smul E h₁ (hunion _ _ (isUpright_void _ _ 0) _ hQ₀ _ (isUpright_bare W h₀ h₁) hu))
    rw [map_smul, hone, smul_eq_mul, mul_one] at h'
    rw [← h', h]
    refine congrArg (fun z => E.unitIso W.base₁ h₁ (E.τ W z)) ?_
    exact ((LinearEquiv.symm_apply_eq _).2 (hone W.base₀ h₀).symm).symm
  refine ⟨fun P => E.unitIso (empty X x) isEmpty_empty (v P.1 P.2), hvalue,
    fun P => hclosed P.1 P.2, fun P n => ?_⟩
  have h := congrArg (E.unitIso (empty X x) isEmpty_empty)
    (key (bare S φ (.empty x n) inferInstance inferInstance) (isUpright_bare _ _ _)
      isEmpty_empty (WeightedXCobordism.isEmpty_empty n) P.1 P.2)
  rw [map_smul, smul_eq_mul, hvalue] at h
  exact h.symm

/-- **The notion back.**  A surgery theory sends a closed connected weighted cobordism to the
number that the formula gives for each surgery presentation of it. -/
theorem value_eq_surgeryValue (hE : IsSurgeryExtendedHQFT S D φ E) (W : WeightedXCobordism X x)
    (h₀ : IsEmpty W.toXCobordism.xBase₀.M) (h₁ : IsEmpty W.toXCobordism.xBase₁.M)
    (Q : SurgeryPresentation (ColouredXGraph.ofXCobordism S φ W.toXCobordism).toXGraph)
    (T : Q.Drawing φ) {N : G → ℕ} {J : ∀ a, Fin (N a) → C}
    (hJ : S.grading.IsRepresentativeSet k N J) :
    E.value W h₀ h₁ = (bare S φ W h₀ h₁).surgeryValue Q T (isGModular hE)
      ⟨D, isNeutralRank hE⟩ hJ := by
  obtain ⟨u, hvalue, hformula, -⟩ := exists_values hE
  exact (hvalue W h₀ h₁).symm.trans
    (hformula ⟨bare S φ W h₀ h₁, isUpright_bare W h₀ h₁⟩ Q T N J hJ)

/-- Two surgery theories of the same data agree on closed connected presented manifolds. -/
theorem value_eq_value (hE : IsSurgeryExtendedHQFT S D φ E) (hE' : IsSurgeryExtendedHQFT S D φ E')
    (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
    (h₁ : IsEmpty W.toXCobordism.xBase₁.M)
    (Q : SurgeryPresentation (ColouredXGraph.ofXCobordism S φ W.toXCobordism).toXGraph)
    (T : Q.Drawing φ) : E.value W h₀ h₁ = E'.value W h₀ h₁ := by
  obtain ⟨N, J, hJ⟩ := (isGModular hE).isModularGraded.isFusionGraded.exists_representativeSet
  rw [value_eq_surgeryValue hE W h₀ h₁ Q T hJ, value_eq_surgeryValue hE' W h₀ h₁ Q T hJ]

/-- **Uniqueness.**  Two surgery theories of the same data are isomorphic, if every upright coloured
graph in a closed connected manifold has a surgery presentation with a drawing.  They all have one, so
the definition determines the theory: `Supplements.isIsomorphic_of_isSurgeryExtendedHQFT`. -/
theorem isIsomorphic [IsAlgClosed k]
    (hQ : ∀ P : (empty X x).Filling S φ, P.graph.IsUpright → ConnectedSpace P.space.W →
      ∃ Q : SurgeryPresentation P.toXGraph, Nonempty (Q.Drawing φ))
    (hE : IsSurgeryExtendedHQFT S D φ E) (hE' : IsSurgeryExtendedHQFT S D φ E') :
    E.IsIsomorphic E' :=
  isIsomorphic_of_presentations hQ hE hE'

/-- **Value.**  A surgery theory sends the sphere of weight `n` to `δⁿ D⁻¹`. -/
theorem value_sphere (hE : IsSurgeryExtendedHQFT S D φ E) (n : ℤ) {N : G → ℕ}
    {J : ∀ a, Fin (N a) → C} (hJ : S.grading.IsRepresentativeSet k N J) :
    E.value (.sphere x n) inferInstance inferInstance = anomaly D hJ ^ n * D⁻¹ :=
  (value_eq_surgeryValue hE (.sphere x n) inferInstance inferInstance _
    (PlainPresentation.sphere φ).drawing hJ).trans
      (surgeryValue_sphere (isGModular hE) (isNeutralRank hE) hJ n)

/-- **Value.**  The empty manifold of weight `n` has the value `δ ^ n`. -/
theorem value_empty (hE : IsSurgeryExtendedHQFT S D φ E) (h0 : D ≠ 0) (n : ℤ) {N : G → ℕ}
    {J : ∀ a, Fin (N a) → C} (hJ : S.grading.IsRepresentativeSet k N J) :
    E.value (.empty x n) inferInstance inferInstance = anomaly D hJ ^ n := by
  obtain ⟨u, -, hformula, hraise⟩ := exists_values hE
  have hu (m : ℤ) := (hformula ⟨sphere S φ m, isUpright_bare _ _ _⟩ _
    (PlainPresentation.sphere φ).drawing N J hJ).trans
      (surgeryValue_sphere (isGModular hE) (isNeutralRank hE) hJ m)
  have h := (hraise ⟨sphere S φ 0, isUpright_bare _ _ _⟩ n).symm.trans (hu (0 + n))
  rw [hu, zpow_zero, one_mul, zero_add] at h
  exact mul_right_cancel₀ (inv_ne_zero h0) h

/-- **Weights add.**  On empty manifolds the weights of a disjoint union add, so their values
multiply. -/
theorem value_empty_add (hE : IsSurgeryExtendedHQFT S D φ E) (m n : ℤ) :
    E.value (.empty x (n + m)) inferInstance inferInstance =
      E.value (.empty x m) inferInstance inferInstance *
        E.value (.empty x n) inferInstance inferInstance := by
  obtain ⟨u, hu, -, hraise⟩ := exists_values hE
  have h := hraise ⟨bare S φ (.empty x n) inferInstance inferInstance, isUpright_bare _ _ _⟩ m
  rw [hu] at h
  exact (hu (.empty x (n + m)) inferInstance inferInstance).symm.trans h

/-- **The conditions are met.**  Every extended graph has a composite with every weighted cobordism
from its surface, and any two have a disjoint union; on these a surgery theory has the image of the
vector and the tensor product of the vectors.  So the vectors, which span the spaces, determine all
operators. -/
theorem exists_vectors_of_composites (hE : IsSurgeryExtendedHQFT S D φ E) :
    ∃ v : ∀ {M : ExtendedXSurface X x}, Upright S φ M → E.space M,
      (∀ M : ExtendedXSurface X x, Submodule.span k (Set.range (v (M := M))) = ⊤) ∧
      (∀ (W : WeightedXCobordism X x) (P : Upright S φ W.base₀), ∃ Q : Upright S φ W.base₁,
        P.1.IsComposite (.ofXCobordism S φ W) Q.1 ∧ E.τ W (v P) = v Q) ∧
      ∀ {M N L : ExtendedXSurface X x} (U : M.DisjointUnion N L) (P : Upright S φ M)
        (P' : Upright S φ N), ∃ Q : Upright S φ L, IsUnion U P.1 P'.1 Q.1 ∧
          E.tensorIso U (v Q) = v P ⊗ₜ v P' := by
  obtain ⟨-, -, -, v, hspan, hpush, hunion, -⟩ := hE
  refine ⟨fun P => v P.1 P.2, fun M => ?_, fun W P => ?_, fun U P P' => ?_⟩
  · refine Eq.trans (congrArg _ (Set.ext fun y => ?_)) (hspan M)
    exact ⟨fun ⟨P, h⟩ => ⟨P.1, P.2, h.symm⟩, fun ⟨P, hP, h⟩ => ⟨⟨P, hP⟩, h.symm⟩⟩
  · obtain ⟨Q, hQ, h⟩ := exists_isComposite W P.1 P.2
    exact ⟨⟨Q, hQ⟩, h, (hpush W P.1 P.2 Q hQ h).symm⟩
  · obtain ⟨Q, hQ, h⟩ := exists_isUnion U P.1 P.2 P'.1 P'.2
    exact ⟨⟨Q, hQ⟩, h, hunion U P.1 P.2 P'.1 P'.2 Q hQ h⟩

/-- **Non-example.**  The vacuum theory is no surgery theory. -/
theorem not_vacuum (h0 : D ≠ 0) :
    ¬ IsSurgeryExtendedHQFT S D φ (ExtendedHQFT.ofHQFT (Model.vacuumHQFT X x 2 k)) := fun hE => by
  have : Nonempty (SphereCobordism.xCobordism x).W :=
    (FieldTheoryResults.SurgeryHQFT.connectedSpace_sphereCobordism x).toNonempty
  obtain ⟨N, J, hJ⟩ := (isGModular hE).isModularGraded.isFusionGraded.exists_representativeSet
  have h := value_sphere hE 0 hJ
  rw [zpow_zero, one_mul] at h
  refine inv_ne_zero h0 (h.symm.trans ?_)
  show (Model.vacuumHQFT X x 2 k).unitIso _ _
    ((Model.vacuumHQFT X x 2 k).τ (SphereCobordism.xCobordism x) _) = 0
  rw [Model.vacuumHQFT_τ_of_nonempty]
  exact map_zero _

/-- **Non-example.**  Without a rank no theory is a surgery theory. -/
theorem not_of_not_isNeutralRank (hD : ¬ IsNeutralRank S D) : ¬ IsSurgeryExtendedHQFT S D φ E :=
  fun hE => hD (isNeutralRank hE)

/-- **The target.**  A surgery theory is over a `K(G, 1)`, which is connected, so over a discrete
space with more than one point there is none. -/
theorem subsingleton_of_discreteTopology [DiscreteTopology X]
    (hE : IsSurgeryExtendedHQFT S D φ E) : Subsingleton X :=
  have := hE.1.1
  PreconnectedSpace.trivial_of_discrete

/-- **The anomaly.**  A theory that forgets the weights is a surgery theory only if `Δ₋ = D`. -/
theorem gaussSum_eq_of_ofHQFT (h0 : D ≠ 0) {H : HQFT.{0} X x 2 k}
    (hE : IsSurgeryExtendedHQFT S D φ (ExtendedHQFT.ofHQFT H)) {N : G → ℕ}
    {J : ∀ a, Fin (N a) → C} (hJ : S.grading.IsRepresentativeSet k N J) :
    neutralGaussSum S (J 1) (hJ.mem 1) false = D := by
  have h0' := value_sphere hE 0 hJ
  have h1' := value_sphere hE 1 hJ
  rw [zpow_zero, one_mul] at h0'
  rw [zpow_one] at h1'
  have e : D / neutralGaussSum S (J 1) (hJ.mem 1) false = 1 :=
    mul_right_cancel₀ (inv_ne_zero h0) ((h1'.symm.trans h0').trans (one_mul _).symm)
  exact ((div_eq_one_iff_eq fun h => by simp [h] at e).1 e).symm

/-- **The notion back.**  Over an algebraically closed field the surgery theories with anomaly that
forget the extension data are the surgery HQFTs of the anomaly free categories, and their rank is
the canonical one. -/
theorem ofHQFT_iff [IsAlgClosed k] [HasFiniteBiproducts C] {H : HQFT.{0} X x 2 k} :
    IsSurgeryExtendedHQFT S D φ (ExtendedHQFT.ofHQFT H) ↔ IsSurgeryHQFT S D φ H :=
  isSurgeryExtendedHQFT_ofHQFT_iff

/-- **Invariance.**  A theory isomorphic to a surgery theory is one. -/
theorem of_isIsomorphic (hE : IsSurgeryExtendedHQFT S D φ E) (h : E.IsIsomorphic E') :
    IsSurgeryExtendedHQFT S D φ E' := by
  obtain ⟨hX, hS, hD, v, hspan, hpush, hunion, hclosed⟩ := hE
  obtain ⟨ρ, hact, hτ, htensor, hunit⟩ := h
  refine ⟨hX, hS, hD, fun {M} P hP => ρ M (v P hP), fun M => ?_, ?_, ?_, ?_⟩
  · have h := congrArg (Submodule.map (ρ M).toLinearMap) (hspan M)
    rw [Submodule.map_top, LinearMap.range_eq_top.2 (ρ M).surjective, Submodule.map_span] at h
    refine le_antisymm le_top (h.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    exact ⟨P, hP, rfl⟩
  · intro W P hP Q hQ hg
    exact (congrArg (ρ W.base₁) (hpush W P hP Q hQ hg)).trans (LinearMap.congr_fun (hτ W) (v P hP))
  · intro M N L U P hP P' hP' Q hQ hU
    have h := LinearMap.congr_fun (htensor U) (v Q hQ)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at h
    rw [h, hunion U P hP P' hP' Q hQ hU, TensorProduct.map_tmul]
    rfl
  · intro P hP Q T N J hJ
    rw [← hclosed P hP Q T N J hJ]
    exact LinearMap.congr_fun (hunit (empty X x) isEmpty_empty) (v P hP)

end Theory

section Ternary

open ShortProofs.SurgeryTernary

variable (φ : FundamentalGroup.Concat X x ≃* Unit)

/-- For the lines of order three and `D = √3` one has `δ = i`. -/
theorem anomaly_ternary {N : Unit → ℕ} {J : ∀ a, Fin (N a) → Lines}
    (hJ : ternary.grading.IsRepresentativeSet ℂ N J) : anomaly root hJ = Complex.I := by
  have hΔ : neutralGaussSum ternary (J 1) (hJ.mem 1) false = -(Complex.I * root) :=
    (neutralGaussSum_ternary (hJ.isRepresentativeSimples 1)).2
  rw [anomaly, hΔ, div_neg, mul_comm, div_mul_eq_div_div, div_self root_ne_zero, one_div,
    Complex.inv_I, neg_neg]

/-- **Value.**  For the lines of order three and `D = √3` the sphere of weight `n`, drawn as surgery
on the kink, has the value `iⁿ / √3`. -/
theorem surgeryValue_kink_ternary (n : ℤ) {N : Unit → ℕ}
    {J : ∀ a, Fin (N a) → Lines} (hJ : ternary.grading.IsRepresentativeSet ℂ N J) :
    (sphere ternary φ n).surgeryValue _ (PlainPresentation.kink φ).drawing isGModular_ternary
      ⟨root, isNeutralRank_root⟩ hJ = Complex.I ^ n * root⁻¹ := by
  have hI := anomaly_ternary hJ
  rw [surgeryValue_kink isGModular_ternary isNeutralRank_root hJ root_ne_zero fun h => ?_, hI]
  rw [anomaly, h, div_zero] at hI
  exact Complex.I_ne_zero hI.symm

/-- **Non-example.**  For the lines of order three the sphere must go to `1 / √3`, so the scalar
theory, with the value `1` on every closed manifold, is no surgery theory. -/
theorem not_scalar (c : ℂˣ) :
    ¬ IsSurgeryExtendedHQFT ternary root φ (scalarTheory x ℂ c) := fun hE => by
  obtain ⟨N, J, hJ⟩ := (isGModular hE).isModularGraded.isFusionGraded.exists_representativeSet
  have h := value_sphere hE 0 hJ
  rw [value_scalarTheory, zpow_zero, one_mul] at h
  have h3 := root_sq
  rw [inv_eq_one.1 h.symm] at h3
  norm_num at h3

end Ternary

end DefectTQFT.SurgeryTheorySanity

end
