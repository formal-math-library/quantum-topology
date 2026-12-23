import Canon.FurtherTheory.GraphHQFT.AnomalyFree.Sanity
import Canon.FurtherTheory.GraphHQFT.Gluing.Closed
import Canon.FurtherTheory.GraphHQFT.SurgeryTheory
import Canon.Lemmas.DefectTQFT.HQFT.TrivialTheory
import Canon.Lemmas.FurtherTheory.GraphHQFT.BareComposite
import Canon.Lemmas.FurtherTheory.GraphHQFT.BinaryLines
import Canon.Lemmas.FurtherTheory.GraphHQFT.ChangeSimples
import Canon.Lemmas.FurtherTheory.GraphHQFT.ChangeTracks
import Canon.Lemmas.FurtherTheory.GraphHQFT.DiscreteTarget
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmptyCobordism
import Canon.Lemmas.FurtherTheory.GraphHQFT.FillingVector
import Canon.Lemmas.FurtherTheory.GraphHQFT.KinkValue
import Canon.Lemmas.FurtherTheory.GraphHQFT.KinkedLoopTrace
import Canon.Lemmas.FurtherTheory.GraphHQFT.Lines
import Canon.Lemmas.FurtherTheory.GraphHQFT.LoopPresentation
import Canon.Lemmas.FurtherTheory.GraphHQFT.ScalarCouponValue
import Canon.Lemmas.FurtherTheory.GraphHQFT.SpherePresentation
import Canon.Lemmas.FurtherTheory.GraphHQFT.SurgeredSpace
import Canon.Lemmas.FurtherTheory.GraphHQFT.UnknotValue
import Canon.Lemmas.HQFT.VacuumHQFT
import Canon.Lemmas.HomotopyGroup.Basic

/-!
# Tests for the surgery HQFT

* The surgery formula: the sphere `S³` has the value `Δ⁻¹`, whether it is presented by the empty
  link or by the unknot with framing `-1`, and the unknot with framing `0` has the value `1`.  A
  coupon without arcs in the sphere multiplies the value by its scalar, a loop with a coupon by the
  trace of the coupon, and a loop with a kink by the trace of the twist and the coupon.  The value
  does not depend on the tracks of the arcs and on the representative set of simple objects and, if
  there is a surgery theory, on the presentation and its drawing.
* The closed invariants: a closed cobordism goes to the value of each of its surgery presentations,
  and the sphere `S³` goes to `D⁻¹`.
* The notion determines the theory: two surgery theories of one crossed category are isomorphic, if
  every coloured graph in a closed connected manifold has a surgery presentation, and every theory
  isomorphic to a surgery theory is one.
* The maps of all cobordisms and the spaces of disjoint unions are read from the vectors of coloured
  graphs: composites and disjoint unions exist, and they have the arcs and coupons of their pieces.
  The vector of a loop in the sphere is the trace of its coupon, divided by the rank.
* The rank `D` is determined by the category: its square is the dimension of the neutral component,
  and for the lines of a group it is `1`.
* Non-examples: the vacuum theory; the trivial theory, if `D ≠ 1`; every theory, if the category is
  modular but not anomaly free.
* The target is a `K(G, 1)`: the trivial theory over a discrete space is a surgery theory of the
  lines over the field with two elements if the space is a point, and only then.
* That a surgery theory exists for every anomaly free category is a theorem, not a test.
-/

noncomputable section

namespace FurtherTheory.GraphHQFT.SurgeryTheorySanity

open Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT HQFT
open CategoryTheory.PivotalCategoryB (scalarDim)
open FieldTheoryResults.SurgeryHQFT (emptyHomeo connectedSpace_sphereCobordism)
open scoped TensorProduct

universe w w' v' v u

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

section Pieces

/-- The numbers of arcs and of coupons of a coloured graph. -/
def size (P : ColouredXGraph S φ) : ℕ × ℕ := (P.graph.arcs, P.graph.coupons)

/-- A composite has the arcs and coupons of the graph to which the cobordism is glued. -/
theorem size_of_composite {W : XCobordism.{0} X x 2} {P : Filling S φ W.xBase₀}
    {Q : Filling S φ W.xBase₁} (F : P.Composite (.ofXCobordism S φ W (.refl _) (.refl _)) Q) :
    size Q.toColouredXGraph = size P.toColouredXGraph := by
  have : IsEmpty (ColouredSurface.ofXManifold S φ W.xBase₀).marks := ⟨fun a => a.2⟩
  have ha := Nat.card_eq_of_bijective _ F.bijective_arc
  have hc := Nat.card_eq_of_bijective _ F.bijective_coupon
  simp only [Nat.card_sum, Nat.card_fin, Nat.card_of_isEmpty] at ha hc
  exact Prod.ext ha.symm (hc.symm.trans (zero_add _))

/-- A disjoint union has the arcs and coupons of both graphs. -/
theorem size_of_disjointUnion {L L' L'' M M' M'' : ColouredSurface S φ}
    {D₀ : L.DisjointUnion L' L''} {D₁ : M.DisjointUnion M' M''} {P : ColouredCobordism L M}
    {P' : ColouredCobordism L' M'} {Q : ColouredCobordism L'' M''}
    (F : ColouredCobordism.DisjointUnion D₀ D₁ P P' Q) :
    size Q.toColouredXGraph = size P.toColouredXGraph + size P'.toColouredXGraph := by
  have ha := Nat.card_eq_of_bijective _ F.bijective_arc
  have hc := Nat.card_eq_of_bijective _ F.bijective_coupon
  simp only [Nat.card_sum, Nat.card_fin] at ha hc
  exact Prod.ext ha.symm hc.symm

end Pieces

section Values

variable [PivotalCategoryB C] (hS : IsAnomalyFree S) {n : G → ℕ} {J : ∀ a, Fin (n a) → C}
  (hJ : S.grading.IsRepresentativeSet k n J)

/-- **The value of the sphere**, presented by the empty link, is `Δ⁻¹`. -/
theorem value_sphere : (PlainPresentation.sphere φ).toSurgeryPresentation.value
    (P := .ofXCobordism S φ (SphereCobordism.xCobordism x)) (PlainPresentation.sphere φ).drawing
      hS hJ = hS.canonicalRank⁻¹ :=
  (congrArg₂ (· * ·) (zpow_neg_one _) (colourSum_sphere φ _ hJ)).trans (mul_one _)

/-- **The value of the sphere**, presented by the unknot with framing `-1`, is also `Δ⁻¹`: the sum
over the colours of the unknot is the Gauss sum `Δ₋ = Δ`. -/
theorem value_kink : (PlainPresentation.kink φ).toSurgeryPresentation.value
    (P := .ofXCobordism S φ (SphereCobordism.xCobordism x)) (PlainPresentation.kink φ).drawing
      hS hJ = hS.canonicalRank⁻¹ :=
  GraphHQFT.value_kink φ hS hJ

/-- **The signs of crossings.**  The sum over the colours of the unknot with framing `-1` is `Δ₋`,
the Gauss sum of the inverse braidings, whether or not it agrees with `Δ₊`. -/
theorem colourSum_kink (hS : S.IsGRibbon) :
    (PlainPresentation.kink φ).toSurgeryPresentation.colourSum
      (P := .ofXCobordism S φ (SphereCobordism.xCobordism x)) (PlainPresentation.kink φ).drawing
        hS hJ = neutralGaussSum S (J 1) (hJ.mem 1) false :=
  GraphHQFT.colourSum_kink φ hS hJ

/-- **The value of the unknot with framing `0`**, which presents the product of a circle and a
sphere, is `Δ⁻² ∑ dim² = 1`. -/
theorem value_unknot [IsAlgClosed k] [HasFiniteBiproducts C] :
    (PlainPresentation.unknot φ).toSurgeryPresentation.value
      (P := .ofXCobordism S φ (unknotCobordism x)) (PlainPresentation.unknot φ).drawing
        hS hJ = 1 := by
  obtain ⟨h, h₀⟩ := AnomalyFreeSanity.canonicalRank_sq hS (hJ.isRepresentativeSimples 1)
  refine (congrArg (_ * ·) ((colourSum_unknot φ _ hJ).trans h.symm)).trans ?_
  change hS.canonicalRank ^ (-(1 : ℤ) - 1) * _ = _
  rw [← zpow_natCast, ← zpow_add₀ h₀]
  norm_num

/-- **The value of a coupon without arcs** in the sphere is its colour, up to the factor of the
sphere. -/
theorem value_coupon (c : k) : (sphereCouponPresentation x).value (P := scalarCoupon S φ c)
    (sphereCouponDrawing x φ) hS hJ = hS.canonicalRank⁻¹ * c :=
  congrArg₂ (· * ·) (zpow_neg_one _) (colourSum_scalarCoupon φ c _ hJ)

/-- **The value of a loop in the sphere** over any loop of the target is the trace of the colour of
its coupon, up to the factor of the sphere. -/
theorem exists_value_loop {V : C} (p : Path x x)
    (hV : S.grading.component (φ (FundamentalGroup.Concat.mk p)) V) (f : V ⟶ V) :
    ∃ (Q : SurgeryPresentation (roundLoop.coloured p φ S hV f).toXGraph) (D : Q.Drawing φ),
      Q.value D hS hJ = hS.canonicalRank⁻¹ * PivotalCategoryB.scalarTrace k f :=
  ⟨_, (roundLoop.plainPresentation p φ).drawing, congrArg₂ (· * ·) (zpow_neg_one _)
    ((SurgeryPresentation.colourSum_of_isEmpty _ _ hJ (inferInstanceAs (IsEmpty (Fin 0)))).trans
      (roundLoop.endScalar_graphValue p φ S hV f _ _ _))⟩

/-- **The value of a loop with a kink** over any loop of the target: the crossing is the twist of
the colour, which leads to the object that the degree makes of it, and the coupon leads back. -/
theorem exists_value_kinkedLoop {V : C} (p : Path x x) (hV : S.grading.component (φ (.mk p)) V)
    (j : (S.action.F (φ (.mk p))).obj V ⟶ V) :
    ∃ (Q : SurgeryPresentation (kinkedLoop.coloured p φ S hV j).toXGraph) (D : Q.Drawing φ),
      Q.value D hS hJ =
        hS.canonicalRank⁻¹ * PivotalCategoryB.scalarTrace k (S.crossedTwist _ V hV ≫ j) := by
  have := hS.isModularGraded.isGRibbon.isSpherical
  exact ⟨_, (kinkedLoop.plainPresentation true p φ).drawing, congrArg₂ (· * ·) (zpow_neg_one _)
    ((SurgeryPresentation.colourSum_of_isEmpty _ _ hJ (inferInstanceAs (IsEmpty (Fin 0)))).trans
      (kinkedLoop.endScalar_graphValue p φ S hV j _ _ _))⟩

variable {P : ColouredXGraph S φ} {Q : SurgeryPresentation P.toXGraph} (D : Q.Drawing φ)

/-- **The value does not depend on the tracks** of the arcs: other tracks give a drawing with other
labels and the same value. -/
theorem exists_value_eq (t : ∀ r, (p : P.Point) × P.Track p (.inl r)) :
    ∃ D' : Q.Drawing φ, (∀ r, D'.tracks (.inl r) = t r) ∧ Q.value D' hS hJ = Q.value D hS hJ := by
  have h : ∀ c, GGraph.between φ (Sum.rec t fun c => D.tracks (.inr c)) D.tracks (.inr c) = 1 :=
    fun c => mul_eq_left.1 (GGraph.elem_trans_symm_mul φ (D.tracks (.inr c)).2 _ _)
  exact ⟨D.changeTracks _ h, fun _ => rfl, D.value_changeTracks _ h hS hJ⟩

/-- **The value does not depend on the representative set** of simple objects. -/
theorem value_eq {n' : G → ℕ} {J' : ∀ a, Fin (n' a) → C}
    (hJ' : S.grading.IsRepresentativeSet k n' J') : Q.value D hS hJ = Q.value D hS hJ' :=
  D.value_eq_value hS hJ hJ'

end Values

variable [PivotalCategoryB C] {D : k} {H H' : HQFT.{0} X x 2 k}

/-- The number that a theory gives to a closed cobordism. -/
def closedValue (H : HQFT.{0} X x 2 k) (W : XCobordism.{0} X x 2) (h₀ : IsEmpty W.xBase₀.M)
    (h₁ : IsEmpty W.xBase₁.M) : k :=
  H.unitIso W.xBase₁ h₁ (H.τ W ((H.unitIso W.xBase₀ h₀).symm 1))

/-- **The closed invariants.**  A surgery theory sends a closed cobordism to the value of every
surgery presentation of it. -/
theorem closedValue_eq (hH : IsSurgeryHQFT S D φ H) (W : XCobordism.{0} X x 2)
    (h₀ : IsEmpty W.xBase₀.M) (h₁ : IsEmpty W.xBase₁.M) :
    ∃ hS : IsAnomalyFree S, hS.canonicalRank = D ∧
      ∀ (Q : SurgeryPresentation (GGraph.ofXCobordism W)) (T : Q.Drawing φ) (N : G → ℕ)
        (J : ∀ a, Fin (N a) → C) (hJ : S.grading.IsRepresentativeSet k N J),
          closedValue H W h₀ h₁ = Q.value (P := .ofXCobordism S φ W) T hS hJ := by
  obtain ⟨-, hS, hD, v, hspan, hglue, hunion, hclosed⟩ := hH
  refine ⟨hS, hD, fun Q T N J hJ => ?_⟩
  obtain ⟨E, hE⟩ := exists_isEmpty_xCobordism x
  have hE₀ : IsEmpty E.xBase₀.M := ⟨fun m => hE.elim (E.incl₀ m)⟩
  have hE₁ : IsEmpty E.xBase₁.M := ⟨fun m => hE.elim (E.incl₁ m)⟩
  let O := Model.emptyX X x 2
  have hO : IsEmpty O.M := inferInstance
  have hE' := isUpright_ofXCobordism (S := S) (φ := φ) E
  have hW := isUpright_ofXCobordism (S := S) (φ := φ) W
  -- the graph in the empty manifold has the value `1`
  have key : ∀ {M : XManifold.{0} X x 2} (h : IsEmpty M.M) (f : O.XHomeomorph E.xBase₀)
      (e : M.XHomeomorph E.xBase₁), H.unitIso M h (v (.ofXCobordism S φ E f e) hE') = 1 :=
    fun h f e => (congrArg (H.unitIso _ h) (fillingVector_filling (v := v) _ hE')).symm.trans
      ((isSpanning_fillingVector hspan hunion).unitIso_of_isEmpty
        ((ColouredCobordism.ofXCobordism S φ E f e).filling hO hE') h hE)
  let f := emptyHomeo O E.xBase₀ hO hE₀
  let f' := emptyHomeo O W.xBase₀ hO h₀
  let g := emptyHomeo O W.xBase₁ hO h₁
  let e := emptyHomeo W.xBase₀ E.xBase₁ h₀ hE₁
  let e' := emptyHomeo O E.xBase₁ hO hE₁
  have hg := hglue W (.ofXCobordism S φ E f e) hE' (.ofXCobordism S φ W f' (.refl _)) hW
    (ColouredCobordism.nonempty_composite_ofXCobordism (W := W) (emptyGluing E W hE h₀) (.refl _)
      f e (.refl _) (.refl _) f' (.refl _) (fun m => h₀.elim m) (fun m => hO.elim m) fun _ => rfl)
  have hu := hunion (FieldTheoryResults.HQFTUnique.emptyUnion hO h₁ hO) (.ofXCobordism S φ E f e') hE'
    (.ofXCobordism S φ W f' (.refl _)) hW (.ofXCobordism S φ W f' g) hW
    ⟨.ofXManifold (FieldTheoryResults.HQFTUnique.emptyUnion hO hO hO),
      ColouredCobordism.nonempty_disjointUnion_ofXCobordism (emptyUnion E W hE) f e' f' (.refl _) f'
        g _ _ (fun m => hO.elim m) (fun m => hO.elim m) (fun m => hO.elim m) fun m => h₁.elim m⟩
  have h := congrArg (H.unitIso O hO) ((LinearEquiv.eq_symm_apply _).2 hu)
  rw [FieldTheoryResults.HQFTUnique.unitIso_tensorIso_symm H _ hO h₁ hO, key, one_mul, hg] at h
  refine Eq.trans ?_ (h.symm.trans (hclosed (.ofXCobordism S φ W f' g) hW Q T N J hJ))
  exact congrArg (fun y => H.unitIso W.xBase₁ h₁ (H.τ W y))
    ((LinearEquiv.eq_symm_apply _).2 (key h₀ f e)).symm

/-- **Value.**  A surgery theory sends the sphere `S³` to `D⁻¹`. -/
theorem closedValue_sphere (hH : IsSurgeryHQFT S D φ H) (h₀ h₁) :
    closedValue H (SphereCobordism.xCobordism x) h₀ h₁ = D⁻¹ := by
  obtain ⟨hS, rfl, h⟩ := closedValue_eq hH _ h₀ h₁
  obtain ⟨N, J, hJ⟩ := hS.isModularGraded.isFusionGraded.exists_representativeSet
  exact (h _ (PlainPresentation.sphere φ).drawing N J hJ).trans (value_sphere hS hJ)

/-- **The value does not depend on the presentation and on its drawing**, if the category has a
surgery theory: all presentations of a coloured graph give the number of its vector. -/
theorem value_eq_value_of_isSurgeryHQFT (hH : IsSurgeryHQFT S D φ H) {P : ColouredXGraph S φ}
    (hP : P.graph.IsUpright) {Q Q' : SurgeryPresentation P.toXGraph} (T : Q.Drawing φ)
    (T' : Q'.Drawing φ) (hS : IsAnomalyFree S) {n n' : G → ℕ} {J : ∀ a, Fin (n a) → C}
    {J' : ∀ a, Fin (n' a) → C} (hJ : S.grading.IsRepresentativeSet k n J)
    (hJ' : S.grading.IsRepresentativeSet k n' J') : Q.value T hS hJ = Q'.value T' hS hJ' := by
  obtain ⟨-, _, -, v, -, -, -, h⟩ := hH
  let R := P.toCobordism (boundary_eq_empty_of_isSurgeryMap Q.isSurgeryMap)
  exact (h R hP Q T n J hJ).symm.trans (h R hP Q' T' n' J' hJ')

/-- The vectors of the coloured graphs in the spaces of a surgery theory. -/
def vectors (hH : IsSurgeryHQFT S D φ H) :
    ∀ {M : XManifold.{0} X x 2} (P : Filling S φ M), P.graph.IsUpright → H.space M :=
  hH.2.choose_spec.2.choose

/-- **The maps of all cobordisms** are read from the vectors: every cobordism out of a surface with
a filling graph has a composite, with the arcs and coupons of this graph. -/
theorem exists_vectors_composite (hH : IsSurgeryHQFT S D φ H) (W : XCobordism.{0} X x 2)
    (P : Filling S φ W.xBase₀) (hP : P.graph.IsUpright) : ∃ (Q : Filling S φ W.xBase₁) (hQ : _),
      size Q.toColouredXGraph = size P.toColouredXGraph ∧
        vectors hH Q hQ = H.τ W (vectors hH P hP) := by
  obtain ⟨Q, hQ, ⟨F⟩⟩ := ColouredCobordism.exists_composite inferInstance P hP
  exact ⟨Q, hQ, size_of_composite F, hH.2.choose_spec.2.choose_spec.2.1 W P hP Q hQ ⟨F⟩⟩

/-- **The spaces of disjoint unions** are read from the vectors: any two filling graphs have a
disjoint union. -/
theorem exists_vectors_union (hH : IsSurgeryHQFT S D φ H) {M N L : XManifold.{0} X x 2}
    (U : M.DisjointUnion N L) (P : Filling S φ M) (hP : P.graph.IsUpright) (P' : Filling S φ N)
    (hP' : P'.graph.IsUpright) : ∃ (Q : Filling S φ L) (hQ : _),
      size Q.toColouredXGraph = size P.toColouredXGraph + size P'.toColouredXGraph ∧
        H.tensorIso U (vectors hH Q hQ) = vectors hH P hP ⊗ₜ vectors hH P' hP' := by
  obtain ⟨Q, hQ, ⟨F⟩⟩ := ColouredCobordism.exists_disjointUnion inferInstance inferInstance
    (L'' := Model.emptyX X x 2) inferInstance (.ofXManifold (FieldTheoryResults.HQFTUnique.emptyUnion
      inferInstance inferInstance inferInstance)) U P hP P' hP'
  exact ⟨Q, hQ, size_of_disjointUnion F,
    hH.2.choose_spec.2.choose_spec.2.2.1 U P hP P' hP' Q hQ ⟨_, ⟨F⟩⟩⟩

/-- **The vector of a loop** in the sphere, over any loop of the target, is the trace of the colour
of its coupon, divided by the rank. -/
theorem exists_unitIso_vectors_loop (hH : IsSurgeryHQFT S D φ H) (p : Path x x) {V : C}
    (hV : S.grading.component (φ (FundamentalGroup.Concat.mk p)) V) (f : V ⟶ V) :
    ∃ (P : Filling S φ (Model.emptyX X x 2)) (hP : P.graph.IsUpright),
      P.toColouredXGraph = roundLoop.coloured p φ S hV f ∧
        H.unitIso _ inferInstance (vectors hH P hP) = D⁻¹ * PivotalCategoryB.scalarTrace k f := by
  have hE : IsEmpty SphereCobordism.emptySurface.M := inferInstance
  obtain ⟨N, J, hJ⟩ := hH.2.choose.isModularGraded.isFusionGraded.exists_representativeSet
  obtain ⟨Q, T, hQ⟩ := exists_value_loop hH.2.choose hJ p hV f
  have : ∀ o, IsEmpty (endSurface (roundLoop.coloured p φ S hV f).space o).M := Bool.rec hE hE
  let P : Filling S φ (Model.emptyX X x 2) :=
    { toColouredXGraph := roundLoop.coloured p φ S hV f
      source := .ofIsEmpty (.empty S φ) _ false
      target := .ofIsEmpty (.empty S φ) _ true }
  refine ⟨P, roundLoop.isUpright, rfl, (hH.2.choose_spec.2.choose_spec.2.2.2 P _ Q T N J hJ).trans
    (hQ.trans ?_)⟩
  rw [hH.2.choose_spec.1]

/-- **Uniqueness.**  Two surgery theories of one crossed category are isomorphic, if every coloured
graph in a closed connected manifold has a surgery presentation. -/
theorem exists_hom_bijective
    (hQ : ∀ P : Filling S φ (Model.emptyX X x 2), P.graph.IsUpright → ConnectedSpace P.space.W →
      ∃ Q : SurgeryPresentation P.toXGraph, Nonempty (Q.Drawing φ))
    (hH : IsSurgeryHQFT S D φ H) (hH' : IsSurgeryHQFT S D φ H') :
    ∃ ρ : HQFT.Hom H H', ∀ M, Function.Bijective (ρ.app M) :=
  exists_hom_bijective_of_presentations hQ hH hH'

/-- **Invariance.**  A theory isomorphic to a surgery theory is a surgery theory. -/
theorem isSurgeryHQFT_of_bijective (hH : IsSurgeryHQFT S D φ H) (ρ : HQFT.Hom H H')
    (hρ : ∀ M, Function.Bijective (ρ.app M)) : IsSurgeryHQFT S D φ H' := by
  obtain ⟨hX, hS, hD, v, hspan, hglue, hunion, hclosed⟩ := hH
  refine ⟨hX, hS, hD, fun {M} P hP => ρ.app M (v P hP), fun M => ?_, ?_, ?_, ?_⟩
  · have h := congrArg (Submodule.map (ρ.app M)) (hspan M)
    rw [Submodule.map_top, LinearMap.range_eq_top.2 (hρ M).2, Submodule.map_span] at h
    refine le_antisymm le_top (h.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    exact ⟨P, hP, rfl⟩
  · intro W P hP Q hQ hc
    exact (congrArg _ (hglue W P hP Q hQ hc)).trans (LinearMap.congr_fun (ρ.app_τ W) (v P hP))
  · intro M N L U P hP P' hP' Q hQ hU
    have h := LinearMap.congr_fun (ρ.app_tensor U) (v Q hQ)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at h ⊢
    rw [h, hunion U P hP P' hP' Q hQ hU, TensorProduct.map_tmul]
  · intro P hP Q T N J hJ
    rw [← hclosed P hP Q T N J hJ]
    exact LinearMap.congr_fun (ρ.app_unit (Model.emptyX X x 2) inferInstance) (v P hP)

/-- **The rank is determined** by the category: all surgery theories have the same. -/
theorem rank_eq_rank {D' : k} (hH : IsSurgeryHQFT S D φ H) (hH' : IsSurgeryHQFT S D' φ H') :
    D = D' := by
  obtain ⟨-, _, rfl, -⟩ := hH
  obtain ⟨-, _, rfl, -⟩ := hH'
  rfl

/-- The square of the rank is the dimension of the neutral component, and it is not zero. -/
theorem rank_sq [IsAlgClosed k] [HasFiniteBiproducts C] (hH : IsSurgeryHQFT S D φ H) {n : ℕ}
    {I : Fin n → C} (hI : S.grading.IsRepresentativeSimples k 1 I) :
    D ^ 2 = ∑ i, scalarDim k (I i) ^ 2 ∧ D ≠ 0 := by
  obtain ⟨-, hS, rfl, -⟩ := hH
  exact AnomalyFreeSanity.canonicalRank_sq hS hI

/-- The surgery theories of the lines of a group have rank `1`. -/
theorem rank_lines (hH : letI := linesPivotal k G; IsSurgeryHQFT (conjLines k G) D φ H) :
    D = 1 := by
  obtain ⟨-, hS, rfl, -⟩ := hH
  exact canonicalRank_conjLines hS

/-- **Non-example.**  The vacuum theory, which vanishes on the sphere, is no surgery theory. -/
theorem not_isSurgeryHQFT_vacuumHQFT (h0 : D ≠ 0) :
    ¬ IsSurgeryHQFT S D φ (Model.vacuumHQFT X x 2 k) := fun hH => by
  have : Nonempty (SphereCobordism.xCobordism x).W := (connectedSpace_sphereCobordism x).toNonempty
  have h := closedValue_sphere hH (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M))
    (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M))
  rw [closedValue, Model.vacuumHQFT_τ_of_nonempty, LinearMap.zero_apply, map_zero] at h
  exact inv_ne_zero h0 h.symm

/-- **Non-example.**  The trivial theory, which sends every closed manifold to `1`, is no surgery
theory of a category with another rank. -/
theorem not_isSurgeryHQFT_trivialHQFT (h1 : D ≠ 1) :
    ¬ IsSurgeryHQFT S D φ (trivialHQFT X x 2 k) := fun hH => by
  have h := closedValue_sphere hH (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M))
    (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M))
  exact h1 (inv_eq_one.1 (h.symm.trans rfl))

/-- **Non-example.**  The graded lines of order three are modular but not anomaly free, and they
have no surgery theory. -/
theorem not_isSurgeryHQFT_ternary {X : Type v'} [TopologicalSpace X] {x : X}
    (φ : FundamentalGroup.Concat X x ≃* Unit) (D : ℂ) (H : HQFT.{0} X x 2 ℂ) :
    ShortProofs.SurgeryTernary.ternary.IsGModular ∧
      ¬ IsSurgeryHQFT ShortProofs.SurgeryTernary.ternary D φ H :=
  ⟨AnomalyFreeSanity.not_isAnomalyFree_ternary.1,
    fun hH => AnomalyFreeSanity.not_isAnomalyFree_ternary.2 hH.2.choose⟩

attribute [local instance] linesPivotal in
/-- **The target is a `K(G, 1)` space**: over a discrete space the trivial theory is a surgery
theory of the lines over the field with two elements if and only if the space is a point. -/
theorem isSurgeryHQFT_trivialHQFT_iff {X : Type} [TopologicalSpace X] [DiscreteTopology X] {x : X}
    (φ : FundamentalGroup.Concat X x ≃* Unit) :
    IsSurgeryHQFT (conjLines (ZMod 2) Unit) 1 φ (trivialHQFT X x 2 (ZMod 2)) ↔ Subsingleton X := by
  refine ⟨fun h => ?_, fun _ => ⟨?_, isAnomalyFree_conjLines _ _, canonicalRank_conjLines _,
    fun P _ => couponProduct (k := ZMod 2) P.toColouredXGraph, fun M => ?_, fun W P _ Q _ h =>
    couponProduct_eq_of_composite (k := ZMod 2) h.some, fun U P _ P' _ Q _ ⟨_, ⟨h⟩⟩ => ?_,
    fun P hP Q D N J hJ => ?_⟩⟩
  · have := h.1.1
    exact ⟨fun a b => (PathConnectedSpace.joined a b).elim fun p => by
      simpa using isPreconnected_univ.constant p.continuous.continuousOn (mem_univ 0) (mem_univ 1)⟩
  · have : Nonempty X := ⟨x⟩
    refine ⟨inferInstance, fun y => ⟨?_, fun n hn => ?_⟩⟩
    · have := FundamentalGroup.subsingleton_of_totallyDisconnected y
      have := Unique.mk' (FundamentalGroup X y)
      exact ⟨.ofUnique⟩
    · have : NeZero n := ⟨by lia⟩
      exact HomotopyGroup.subsingleton_of_totallyDisconnected y
  · obtain ⟨W, h₀, ⟨e⟩⟩ := exists_bounding M
    have key : ∀ {k : Type} [Field k] {s : Set k}, 1 ∈ s → Submodule.span k s = ⊤ := fun h =>
      (Ideal.eq_top_iff_one _).2 (Submodule.subset_span h)
    exact key (k := ZMod 2) ⟨.ofXCobordism _ φ W (emptyHomeo (Model.emptyX X x 2) W.xBase₀
      inferInstance h₀) e, isUpright_ofXCobordism W, rfl⟩
  · refine (congrArg (TensorProduct.lid (ZMod 2) (ZMod 2)).symm (couponProduct_union h)).trans ?_
    rw [TensorProduct.lid_symm_apply, ← smul_eq_mul, ← TensorProduct.smul_tmul, smul_eq_mul,
      mul_one]
    rfl
  · have hN : ∀ a, N a = 1 := fun a => by
      obtain ⟨e, -⟩ := exists_equiv_fibre_lines (hJ.isRepresentativeSimples a)
      have : Unique {b : Unit // (MonoidHom.id Unit) b = a} := ⟨⟨⟨(), rfl⟩⟩, fun b => rfl⟩
      simpa using Fintype.card_congr e
    have : ∀ a, Unique (Fin (N a)) := fun a => by rw [hN a]; infer_instance
    have h : Q.colourSum D (isAnomalyFree_conjLines _ _).isModularGraded.isGRibbon hJ =
        couponProduct P.toColouredXGraph := by
      rw [SurgeryPresentation.colourSum, Fintype.sum_unique]
      have hd : ∀ Y : PointedSkel (ZMod 2) Unit, scalarDim (ZMod 2) Y = 1 := fun Y =>
        scalarTrace_line (𝟙 Y)
      simp only [hd, Finset.prod_const_one, one_mul]
      exact endScalar_graphValue_eq_couponProduct hP D _ _ _
    refine Eq.symm ((congrArg₂ (· * ·) ?_ h).trans (one_mul _))
    rw [canonicalRank_conjLines, one_zpow]

end FurtherTheory.GraphHQFT.SurgeryTheorySanity

end
