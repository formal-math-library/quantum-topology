import Canon.DefectTQFT.Orbifold.OrbifoldDatum
import Canon.Lemmas.DefectTQFT.Examples.Plane.Datum
import Canon.Lemmas.DefectTQFT.Examples.PointSign
import Canon.Lemmas.DefectTQFT.Examples.PointTheory
import Canon.Lemmas.DefectTQFT.Orbifold.DualParts
import Canon.Lemmas.DefectTQFT.Orbifold.RestrictedData
import Canon.Lemmas.DefectTQFT.TrivialRT.DA.Labels
import Canon.Lemmas.DefectTQFT.TrivialRT.DA.SphericalModels
import Canon.Lemmas.StateSum.Examples
import Canon.Lemmas.TensorCat.VecG.SemisimpleSpherical
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests of orbifold data

Points on lines, with the trivial theory: the first label on lines and the two labels of points
make an orbifold datum, the second label on lines none.  For the theory that counts the points
with the second label the first label on all strata makes a datum, while the two labels on points
make none, as a move changes that number.  The dual
of the boundary of the triangle has a point on each edge, with the signs that a boundary induces.
In dimension two a side and the common boundary of a move have agreeing orientations, and the
algebra of functions on two colours, separable with the diagonal coproduct, gives a datum with two
states on the common boundary of each move; with another weight at negative points it gives none.
In dimension three a theory that gives every point one weight has a datum only for the weight one.
-/

noncomputable section

namespace DefectTQFT.OrbifoldDatumSanity

open CategoryTheory MonoidalCategory PointModel

/-- The empty manifold has no vertices. -/
theorem vertices_unit : (𝟙_ (DefectObj pointData)).complex.vertices = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => Bool.false_ne_true h

/-- An orbifold datum. -/
def pointDatum : OrbifoldDatum (trivialTheory ℚ) :=
  datum ℚ vertices_unit

/-- The datum has the first label on lines and different labels on the two kinds of points. -/
theorem pointDatum_labels :
    pointDatum.toOrbifoldLabels.label 0 = (true : Bool) ∧
      pointDatum.toOrbifoldLabels.pos = (true : Bool) ∧
        pointDatum.toOrbifoldLabels.neg = (false : Bool) :=
  ⟨rfl, rfl, rfl⟩

/-- An orbifold datum for a theory that is not constant: the sign of the number of points with
the second label. -/
def signPointDatum : OrbifoldDatum (signTheory ℚ) :=
  signDatum ℚ vertices_unit

/-- It has the first label on all strata. -/
theorem signPointDatum_labels :
    signPointDatum.toOrbifoldLabels.label 0 = (true : Bool) ∧
      signPointDatum.toOrbifoldLabels.pos = (true : Bool) ∧
        signPointDatum.toOrbifoldLabels.neg = (true : Bool) :=
  ⟨rfl, rfl, rfl⟩

/-- So the theory has a datum with these labels: the two sides of each move are bordisms to one
decorated sphere. -/
theorem exists_datum_signTheory :
    ∃ A : OrbifoldDatum (signTheory ℚ), A.toOrbifoldLabels = lineTuple true true :=
  ⟨signPointDatum, rfl⟩

/-- The theory is not constant: it tells the two sides of a move with the two labels on points
apart. -/
theorem signTheory_not_constant :
    ∃ (E : DefectObj pointData) (B B' : DefectBordism (𝟙_ (DefectObj pointData)) E),
      (signTheory ℚ).map B.toHom ≠ (signTheory ℚ).map B'.toHom :=
  exists_map_ne_signTheory ℚ vertices_unit

/-- No orbifold datum has the second label on lines, whose points none of the data separate. -/
theorem not_datum_second_label (k : Type) [Field k] (Z : DefectObj pointData ⥤ ModuleCat.{0} k)
    [Z.Braided] (A : OrbifoldDatum Z) : A.toOrbifoldLabels ≠ lineTuple false := by
  intro h
  have h3 : 3 ∈ (A.toOrbifoldLabels.sphereComplex 1).vertices := by
    rw [h, sphereComplex_eq]
    show (((lineTuple false).dualComplex 0 (simplexBoundaryBall 1 Finset.univ)
      (boundarySign 1)).label {3}).isSome = true
    rw [label_dualComplex (F := SideFace Finset.univ) (fun _ => Iff.rfl)]
    decide +kernel
  exact not_isModelledAt_sphere 1 (h ▸ A.isModelledAt 1 3 h3)

/-- The theory that gives minus one to the number of points with the second label has no orbifold
datum with the first label on lines: the two sides of a move have different numbers of them. -/
theorem not_datum_sign (A : OrbifoldDatum (signTheory ℚ)) :
    A.toOrbifoldLabels ≠ lineTuple true :=
  not_datum_signTheory ℚ A

/-- **A datum in the plane.**  The theory of two colours, which evaluates line graphs in the
algebra of functions on them, has the datum of that algebra: the line, and points of weight one
for product and coproduct. -/
def planeDatum : OrbifoldDatum (ColourModel.theory Bool (PlaneModel.pointValue (2 : ℚ))) :=
  PlaneModel.colourDatum Bool 2

/-- It has the first kind of point at both signs. -/
theorem planeDatum_labels : planeDatum.toOrbifoldLabels = PlaneModel.planeTuple true :=
  rfl

/-- The vector of a side of a move is not a single state: both constant states on the common
boundary occur in it with coefficient one. -/
theorem planeDatum_two_states (S : Finset (Fin 4)) (hS : S.Nonempty) (hS' : S ≠ Finset.univ)
    (ε : ℤˣ) (φ : ColourModel.State (DefectObj.empty PlaneModel.triangleData) Bool) :
    ∃ (E : DefectObj PlaneModel.triangleData)
      (B : DefectBordism (DefectObj.empty PlaneModel.triangleData) E)
      (ψ ψ' : ColourModel.State E Bool),
      B.complex = planeDatum.toOrbifoldLabels.ballComplex S ε ∧ ψ ≠ ψ' ∧
        ColourModel.amplitude (PlaneModel.pointValue (2 : ℚ)) B.toPrebordism φ ψ = 1 ∧
          ColourModel.amplitude (PlaneModel.pointValue (2 : ℚ)) B.toPrebordism φ ψ' = 1 := by
  obtain ⟨E, B, -, hE, hB, -⟩ := planeDatum.map_move S hS hS' ε
  have hSc : Sᶜ.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
  obtain ⟨hinj, hone⟩ := PlaneModel.amplitude_side_const (2 : ℚ) hS hSc hE hB φ
  exact ⟨E, B, _, _, hB, hinj.ne Bool.false_ne_true, hone false, hone true⟩

/-- With weight two at negative points the same theory has no datum: the product after the
coproduct is twice the identity. -/
theorem not_planeDatum
    (O : OrbifoldDatum (ColourModel.theory Bool (PlaneModel.pointValue (2 : ℚ)))) :
    O.toOrbifoldLabels ≠ PlaneModel.planeTuple false :=
  PlaneModel.toOrbifoldLabels_ne 2 (by norm_num) O

section Weight

open ColourModel

universe u

variable {n : ℕ} {D : DefectData.{u} n} {k : Type} [Field k]

/-- A side of a move has as many points as facets. -/
theorem pointWeight_ballComplex (t : k) (A : OrbifoldLabels D) (S : Finset (Fin (n + 2)))
    (ε : ℤˣ) : pointWeight (fun _ => t) (A.ballComplex S ε) = t ^ S.card := by
  classical
  let f : Fin (n + 2) → ℕ := fun i => barycentreNumber (Finset.univ.erase i)
  have hset : ∀ i, vertexSetOf (n + 2) (f i) = Finset.univ.erase i := fun i =>
    vertexSetOf_barycentreNumber _
  have hcard : ∀ i : Fin (n + 2), (Finset.univ.erase i).card = n + 1 := fun i => by simp
  have hf : Function.Injective f := fun i j h => by
    by_contra hne
    refine Finset.notMem_erase i Finset.univ ?_
    rw [← hset i, h, hset j]
    exact Finset.mem_erase.2 ⟨hne, Finset.mem_univ i⟩
  have hmem : ∀ i ∈ S, f i ∈ (A.ballComplex S ε).vertexFinset := fun i hi => by
    have hc : chainOf (n + 2) {f i} = {Finset.univ.erase i} := by simp [chainOf, hset]
    refine StratifiedComplex.mem_vertexFinset.2 (Option.isSome_iff_exists.2
      ⟨_, if_pos ⟨⟨fun m hm => ?_, ?_⟩, fun s hs => ?_⟩⟩)
    · rw [Finset.mem_singleton.1 hm, hset]
    · rw [hc]
      refine ⟨Finset.singleton_nonempty _, fun s hs => ?_, by simp⟩
      rw [Finset.mem_singleton.1 hs]
      exact ⟨Finset.card_pos.1 (by rw [hcard]; omega), i, hi, Finset.notMem_erase i _⟩
    · rw [hc, Finset.mem_singleton] at hs
      rw [hs, hcard]
  have hval : ∀ v ∈ (A.ballComplex S ε).vertexFinset,
      weightAt (fun _ => t) ((A.ballComplex S ε).label {v}) = if v ∈ S.image f then t else 1 := by
    intro v hv
    rw [StratifiedComplex.mem_vertexFinset] at hv
    obtain ⟨⟨hne, i, hi, his⟩, hnum, hle⟩ := mem_faces_of_mem_vertices_dualComplex hv
    have hc : dualCell (chainOf (n + 2) {v}) = vertexSetOf (n + 2) v := by simp [dualCell, chainOf]
    have hlab : (A.ballComplex S ε).label {v} = some (A.stratum (vertexSetOf (n + 2) v).card
        (simplexBoundaryOrientation n ε ((vertexSetOf (n + 2) v).sort (· ≤ ·)))) := by
      rw [← hc]
      refine if_pos ?_
      by_contra h
      exact Option.isSome_iff_ne_none.1 hv (if_neg h)
    split_ifs with h
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      rw [hlab, hset, hcard, OrbifoldLabels.stratum, dif_neg (by omega), weightAt_zero]
    · refine weightAt_of_ne _ fun y hy => h (Finset.mem_image.2 ⟨i, hi, ?_⟩)
      have h0 := A.stratum_fst_val hne.card_pos hle
        (simplexBoundaryOrientation n ε ((vertexSetOf (n + 2) v).sort (· ≤ ·)))
      rw [Option.some_inj.1 (hlab.symm.trans hy)] at h0
      rw [← hnum]
      refine congrArg barycentreNumber (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
      · exact Finset.mem_erase.2 ⟨fun e => his (e ▸ hx), Finset.mem_univ x⟩
      · rw [hcard]
        simp only [Fin.val_zero] at h0
        omega
  rw [pointWeight, Finset.prod_congr rfl hval, Finset.prod_ite_mem, Finset.inter_eq_right.2 ?_,
    Finset.prod_const, Finset.card_image_of_injective _ hf]
  exact Finset.image_subset_iff.2 hmem

/-- With one colour the theory tells two bordisms apart by the weights of their points. -/
theorem map_eq_iff_pointWeight (w : D.Label 0 → k) {E : DefectObj D}
    (B B' : DefectBordism (𝟙_ (DefectObj D)) E) :
    (theory Unit w).map B.toHom = (theory Unit w).map B'.toHom ↔
      pointWeight w B.complex = pointWeight w B'.complex := by
  have unit {M : DefectObj D} (φ ψ : State M Unit) : φ = ψ := Colouring.ext (funext fun _ => rfl)
  have amp (W : DefectBordism (𝟙_ (DefectObj D)) E) (φ : State (𝟙_ (DefectObj D)) Unit)
      (ψ : State E Unit) : amplitudeHom w W.toHom φ ψ = pointWeight w W.complex := by
    rw [amplitudeHom_toHom, amplitude, numColourings, Nat.card_eq_one_iff_unique.2
      ⟨⟨fun a b => Subtype.ext (Colouring.ext (funext fun _ => rfl))⟩,
        ⟨⟨fun _ => (), fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩, unit _ _, unit _ _⟩⟩,
      Nat.cast_one, mul_one]
    rfl
  let φ : State (𝟙_ (DefectObj D)) Unit := State.ofFun _ fun _ => ()
  let ψ : State E Unit := State.ofFun _ fun _ => ()
  constructor
  · intro h
    have hcoe (W : DefectBordism (𝟙_ (DefectObj D)) E) : DFunLike.coe (F := State E Unit →₀ k)
        (amplitudeMap Unit w W.toHom (Finsupp.single φ 1)) ψ = pointWeight w W.complex := by
      classical
      rw [amplitudeMap_single, Finsupp.finsetSum_apply]
      simp [amp, Finsupp.single_apply]
    rw [← hcoe B, ← hcoe B', show amplitudeMap Unit w B.toHom = amplitudeMap Unit w B'.toHom from
      congrArg ModuleCat.Hom.hom h]
  · intro h
    refine congrArg ModuleCat.ofHom (Finsupp.basisSingleOne.ext fun φ => ?_)
    simp only [Finsupp.coe_basisSingleOne, amplitudeMap_single, amp, h]

/-- Complex vector spaces give labels of three-dimensional data that have the transverse spheres of
duals around them. -/
theorem exists_hasLowerSpheres : ∃ A : OrbifoldLabels (trivialRTData ℂ), A.HasLowerSpheres := by
  let Vec := TensorCat.VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 1)) ℂˣ)
  have : TensorCat.IsSphericalFusion ℂ Vec := ⟨⟩
  obtain ⟨A, hA⟩ := exists_sphericalLabels (fun _ : Fin 1 => 𝟙_ Vec)
    (fun _ => StateSum.isSimpleObject_unit ℂ) (fun i j _ => Subsingleton.elim i j)
    (fun X hX => by
      obtain ⟨g, ⟨e⟩, -⟩ := TensorCat.VecG.existsUnique_iso_single hX
      obtain ⟨h, ⟨e'⟩, -⟩ := TensorCat.VecG.existsUnique_iso_single
        (StateSum.isSimpleObject_unit ℂ (C := Vec))
      obtain rfl := Subsingleton.elim g h
      exact ⟨0, ⟨e ≪≫ e'.symm⟩⟩)
    (by rw [TensorCat.VecG.additiveCategoryDim_eq_card]; simp)
  exact ⟨A, IsSphericalOrbifoldDatum.hasLowerSpheres hA⟩

/-- **All moves count.**  In dimension three the theory that gives every point the weight `t ≠ 0`
has a datum if and only if `t = 1`.  The moves between one tetrahedron and four change the number of
points by three, so they keep the value also when `t ^ 3 = 1`; those between two and three change it
by one. -/
theorem nonempty_datum_iff {t : ℂ} (ht : t ≠ 0) :
    Nonempty (OrbifoldDatum (theory Unit fun _ : (trivialRTData ℂ).Label 0 => t)) ↔ t = 1 := by
  constructor
  · rintro ⟨A⟩
    obtain ⟨E, B, B', -, hB, -, hB', -, h⟩ := A.map_move {0, 1} (by simp) (by decide) 1
    rw [map_eq_iff_pointWeight, hB, hB', pointWeight_ballComplex, pointWeight_ballComplex,
      show ({0, 1} : Finset (Fin 5)).card = 2 from rfl,
      show ({0, 1}ᶜ : Finset (Fin 5)).card = 3 from rfl] at h
    exact mul_left_cancel₀ (pow_ne_zero 2 ht) (by rw [mul_one, ← pow_succ, h])
  · rintro rfl
    obtain ⟨A, hA⟩ := exists_hasLowerSpheres
    refine ⟨⟨A, OrbifoldLabels.isModelledAt_sphereComplex hA, fun S hS hS' ε => ?_⟩⟩
    obtain ⟨E, B, B', hE, hB, hBo, hB', hBo'⟩ :=
      OrbifoldLabels.exists_sideBordisms_of_lowerSpheres hA hS
        (by rwa [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]) ε
    refine ⟨E, B, B', hE, hB, fun _ _ => congrFun hBo _, hB', fun _ _ => congrFun hBo' _,
      (map_eq_iff_pointWeight _ B B').2 ?_⟩
    rw [hB, hB', pointWeight_ballComplex, pointWeight_ballComplex, one_pow, one_pow]

end Weight

/-- The middles of the edges `01` and `02` of the oriented triangle are points of opposite signs,
and get the two labels; the vertex `0` lies on a line. -/
theorem sphereComplex_signs :
    ((lineTuple true).sphereComplex 1).label {3} =
        some (⟨0, true⟩ : Σ i, pointLabels i) ∧
      ((lineTuple true).sphereComplex 1).label {5} =
        some (⟨0, false⟩ : Σ i, pointLabels i) ∧
      ((lineTuple true).sphereComplex 1).label {1} =
        some (⟨1, true⟩ : Σ i, pointLabels i) ∧
      ((lineTuple true).sphereComplex (-1)).label {3} =
        some (⟨0, false⟩ : Σ i, pointLabels i) := by
  simp only [sphereComplex_eq]
  refine ⟨(label_dualComplex (F := SideFace Finset.univ) (fun _ => Iff.rfl) _).trans ?_,
    (label_dualComplex (F := SideFace Finset.univ) (fun _ => Iff.rfl) _).trans ?_,
    (label_dualComplex (F := SideFace Finset.univ) (fun _ => Iff.rfl) _).trans ?_,
    (label_dualComplex (F := SideFace Finset.univ) (fun _ => Iff.rfl) _).trans ?_⟩ <;>
    rfl

/-- The two sides of the move between the edge `01` and the other two edges: the middle of `01`
has the positive label, that of `12` on the opposite side the negative one. -/
theorem ballComplex_signs :
    ((lineTuple true).ballComplex {2} 1).label {3} =
        some (⟨0, true⟩ : Σ i, pointLabels i) ∧
      ((lineTuple true).ballComplex {2}ᶜ (-1)).label {6} =
        some (⟨0, false⟩ : Σ i, pointLabels i) := by
  simp only [ballComplex_eq]
  refine ⟨(label_dualComplex (F := SideFace {2}) (fun _ => Iff.rfl) _).trans ?_,
    (label_dualComplex (F := SideFace {2}ᶜ) (fun _ => Iff.rfl) _).trans ?_⟩ <;>
    rfl

/-- The common boundary of the edge `12` and the other two edges is the pair of points `1` and
`2`, with the signs of the boundary of `12`, and with nothing to omit one lists `12` itself. -/
theorem seamSign_values :
    seamSign 1 {0} 1 {1} = -1 ∧ seamSign 1 {0} 1 {2} = 1 ∧
      seamSign 1 {0} (-1) {2} = -1 ∧ seamSign 1 {0} 1 ∅ = 1 := by
  have h : ∀ (S : Finset (Fin 3)) (ε : ℤˣ) (f : Finset (Fin 3)),
      seamSign 1 S ε f = endSign S ε f := fun S ε f => by
    rw [endSign, seamSign, sort_eq_listing, sort_eq_listing]
  simp only [h]
  decide +kernel

/-- The two sides of every move have a boundary with the same signs. -/
theorem endsAt_sides (S : Finset (Fin 3)) (h : S.Nonempty) (h' : S ≠ Finset.univ) (ε : ℤˣ) :
    EndsAt S ε S ε ∧ EndsAt S ε Sᶜ (-ε) :=
  endsAt_moves S h h' ε

/-- The sign of a simplex on top of its stratum in a decorated dual. -/
theorem orient_dual {N n c : ℕ} {D : DefectData.{0} n} (A : OrbifoldLabels D)
    {K : PreAbstractSimplicialComplex (Fin N)} {σ : Finset (Fin N) → ℤˣ} {u : Finset ℕ}
    (hu : IsNumberedChain K u) (hc : ∀ s ∈ chainOf N u, s.card + c ≤ n + 1)
    (hi : u.card + c =
      ((A.stratum (dualCell (chainOf N u)).card (σ (dualCell (chainOf N u)))).1 : ℕ) + 1) :
    (A.dualComplex c K σ).orient u = endFactor n c (dualCell (chainOf N u)).card *
      dualOrientation σ ((u.sort (· ≤ ·)).map (vertexSetOf N)) :=
  if_pos ⟨_, if_pos ⟨hu, hc⟩, hi⟩

/-- In dimension two the side of one triangle of a move and the common boundary agree, with the
signs of an outgoing end: at the middle of the edge `12` the positive point `6` and the line from
there to the middle `14` of the triangle, and along the edge from `2` to `6` the line and the
triangle on `2`, `6`, `14`. -/
theorem seam_ball_signs_two {D : DefectData.{0} 2} (A : OrbifoldLabels D) :
    (A.seamComplex {0} 1).orient {6} = 1 ∧ (A.seamComplex {0} 1).orient {2, 6} = -1 ∧
      (A.ballComplex {0} 1).orient {6, 14} = -1 ∧ (A.ballComplex {0} 1).orient {2, 6, 14} = 1 := by
  have v2 : vertexSetOf 4 2 = {1} := by decide
  have v6 : vertexSetOf 4 6 = {1, 2} := by decide
  have v14 : vertexSetOf 4 14 = {1, 2, 3} := by decide
  have n26 : ({2, 6} : Finset ℕ).sort (· ≤ ·) = [2, 6] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by simp) (by simp), Finset.sort_singleton]
  have n614 : ({6, 14} : Finset ℕ).sort (· ≤ ·) = [6, 14] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by simp) (by simp), Finset.sort_singleton]
  have n2614 : ({2, 6, 14} : Finset ℕ).sort (· ≤ ·) = [2, 6, 14] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by simp) (by simp),
      Finset.sort_insert (r := (· ≤ ·)) (by simp) (by simp), Finset.sort_singleton]
  have d1 : ({1, 2} : Finset (Fin 4)) \ {1} = {2} := by decide
  have d2 : ({1, 2, 3} : Finset (Fin 4)) \ {1, 2} = {3} := by decide
  have t12 : [1, 2].toFinset = ({1, 2} : Finset (Fin 4)) := by decide
  have t123 : [1, 2, 3].toFinset = ({1, 2, 3} : Finset (Fin 4)) := by decide
  have e0 : ({0}ᶜ \ {1, 2} : Finset (Fin 4)) = {3} := by decide
  have s12 : ({1, 2} : Finset (Fin 4)).sort (· ≤ ·) = [1, 2] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by simp) (by simp), Finset.sort_singleton]
  have s123 : ({1, 2, 3} : Finset (Fin 4)).sort (· ≤ ·) = [1, 2, 3] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by simp) (by simp),
      Finset.sort_insert (r := (· ≤ ·)) (by simp) (by simp), Finset.sort_singleton]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [OrbifoldLabels.seamComplex, OrbifoldLabels.ballComplex]
    rw [orient_dual A]
  all_goals
    first
    | (refine ⟨by decide +kernel, ?_, ?_, ?_⟩ <;>
        simp [chainOf, IsChain, Set.Pairwise, v2, v6, v14, simplexBoundarySeam,
          simplexBoundaryBall] <;> decide)
    | decide +kernel
    | (simp [chainOf, dualCell, v2, v6, v14, OrbifoldLabels.stratum]; done)
    | (simp only [n26, n614, n2614, Finset.sort_singleton, List.map, v2, v6, v14, dualOrientation,
          flagSign, flagList, Finset.sdiff_empty, d1, d2, s12, s123, List.append_nil,
          List.cons_append, List.nil_append, listingSign, seamSign, t12, t123, e0]
       decide +kernel)

/-- So the line and the triangle of that side end in the common boundary with its orientations:
read with the new direction before the vertex of the end, they have the signs there. -/
theorem datum_seam_agrees_two {D : DefectData.{0} 2} {k : Type} [Field k]
    {Z : DefectObj D ⥤ ModuleCat.{0} k} [Z.Braided] (A : OrbifoldDatum Z) :
    (A.toOrbifoldLabels.seamComplex {0} 1).orient {6} =
        (A.toOrbifoldLabels.ballComplex {0} 1).orient {6, 14} * shuffleSign {14} {6} ∧
      (A.toOrbifoldLabels.seamComplex {0} 1).orient {2, 6} * shuffleSign {6} {2} =
        (A.toOrbifoldLabels.ballComplex {0} 1).orient {2, 6, 14} * shuffleSign {6, 14} {2} := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := seam_ball_signs_two A.toOrbifoldLabels
  rw [h₁, h₂, h₃, h₄]
  decide

/-- In dimension two the oriented moves up to exchanging their sides are those between one
triangle and three, four for each orientation by the place of the new vertex in the order, and six
between two triangles and two, which are counted from either side. -/
theorem moves_two :
    ((Finset.univ : Finset (Finset (Fin 4) × ℤˣ)).filter fun p => p.1.card = 1).card = 8 ∧
      ((Finset.univ : Finset (Finset (Fin 4) × ℤˣ)).filter fun p => p.1.card = 2).card = 12 ∧
      ∀ p : Finset (Fin 4) × ℤˣ, p.1.Nonempty → p.1 ≠ Finset.univ →
        p.1.card = 1 ∨ p.1.card = 2 ∨ p.1ᶜ.card = 1 := by
  refine ⟨by decide, by decide, ?_⟩
  decide

/-- In dimension three the oriented moves up to exchanging their sides are ten that replace one
tetrahedron and twenty that replace two. -/
theorem moves_three :
    ((Finset.univ : Finset (Finset (Fin 5) × ℤˣ)).filter fun p => p.1.card = 1).card = 10 ∧
      ((Finset.univ : Finset (Finset (Fin 5) × ℤˣ)).filter fun p => p.1.card = 2).card = 20 ∧
      ∀ p : Finset (Fin 5) × ℤˣ, p.1.Nonempty → p.1 ≠ Finset.univ →
        (p.1.card = 1 ∨ p.1.card = 2) ∨ (p.1ᶜ.card = 1 ∨ p.1ᶜ.card = 2) := by
  refine ⟨by decide, by decide, ?_⟩
  decide

/-- The labels of a datum and the spheres of the data around them form defect data: one label in
each positive index and the two for points, each sphere decorated with these labels alone. -/
theorem exists_restrictedData {n : ℕ} {D : DefectData.{0} n} {k : Type} [Field k]
    {Z : DefectObj D ⥤ ModuleCat.{0} k} [Z.Braided] (A : OrbifoldDatum Z) :
    ∃ (E : DefectData.{0} n) (f : ∀ i, E.Label i → D.Label i),
      (∀ i, Function.Injective (f i)) ∧
      (∀ i x, (∃ y, f i y = x) ↔ A.toOrbifoldLabels.Uses ⟨i, x⟩) ∧
      ∀ (i : Fin n) (y : E.Label i.castSucc) (ε : ℤˣ) (S : StratifiedComplex D.Label (i + 1))
        (s : Finset ℕ) (x : Σ i, D.Label i),
        StratifiedComplex.Class.mk S = D.adjacency i (f _ y) ε → S.label s = some x →
          ∃ z, f x.1 z = x.2 :=
  ⟨A.restrictedData, fun _ => Subtype.val, fun _ => Subtype.val_injective,
    fun _ x => ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩,
    fun _ y _ _ _ x hS hx => ⟨⟨x.2, A.uses_of_class y.2 hS hx⟩, rfl⟩⟩

end DefectTQFT.OrbifoldDatumSanity

end
