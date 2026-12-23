import Canon.KhovanovRozansky.CobordismMap
import Canon.KhovanovRozansky.CobordismMap.Witnesses.KinkMove
import Canon.KhovanovRozansky.CobordismMap.Witnesses.MarkErasing
import Canon.KhovanovRozansky.CobordismMap.Witnesses.MarkedClasses
import Canon.KhovanovRozansky.CobordismMap.Witnesses.Merge
import Canon.KhovanovRozansky.CobordismMap.Witnesses.NothingInside
import Canon.KhovanovRozansky.CobordismMap.Witnesses.TensorWithOutside
import Canon.KhovanovRozansky.CobordismMap.Witnesses.Triangle
import Canon.KhovanovRozansky.LinkHomology.Sanity
import Canon.KhovanovRozansky.Saddle.Sanity
import Canon.KhovanovRozansky.Trace
import Canon.Knot.Movie.Sanity
import Canon.Lemmas.KhovanovRozansky.BigonMove
import Canon.Lemmas.KhovanovRozansky.EquivalenceUnique
import Canon.Lemmas.KhovanovRozansky.InsideComplex
import Canon.Lemmas.KhovanovRozansky.MergeUnique
import Canon.Lemmas.KhovanovRozansky.ShiftZero
import Canon.Lemmas.KhovanovRozansky.FactorCoordinates
import Canon.Lemmas.KhovanovRozansky.ChainClasses
import Canon.Lemmas.KhovanovRozansky.ClosedDiagram
import Canon.Lemmas.KhovanovRozansky.ClosingArc
import Canon.Lemmas.KhovanovRozansky.DifferentialEntries
import Canon.Lemmas.KhovanovRozansky.ForgetChains
import Canon.Lemmas.KhovanovRozansky.KinkUnique
import Canon.Lemmas.KhovanovRozansky.MorseUnique
import Canon.Lemmas.KhovanovRozansky.SplitUnique
import Canon.Lemmas.KhovanovRozansky.KinkDiscUnique
import Canon.Lemmas.KhovanovRozansky.BaseIndex
import Canon.Lemmas.KhovanovRozansky.ChiConstantTerm
import Canon.Lemmas.KhovanovRozansky.DiscComposition
import Canon.Lemmas.KhovanovRozansky.SaddleTrace
import Canon.Lemmas.KhovanovRozansky.MatchedMaps
import Canon.Lemmas.KhovanovRozansky.SplitPolynomial
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OutsideDegree
import Canon.KhovanovRozansky.CobordismMap.Sanity.Witnesses.TwoKinks
import Canon.KhovanovRozansky.CobordismMap.SanityModels
import Canon.Lemmas.KhovanovRozansky.ReplaceComm

/-!
# Tests for the maps assigned to the steps of a movie

On crossingless diagrams the Morse maps are computed: a birth is exactly `±ι`, a death of the
circle exactly the coefficient of `xⁿ⁻¹` times `±1 / (n + 1)`, a saddle of four marks exactly
`±η`, whose other parameters `r` give the same map of homology, and with `ζ = ±1 / (n + 1)` the
trace undoes the saddle up to sign.  The sphere vanishes for `n ≥ 2`; saddles have step maps, not
zero.  Erasing marks keeps the closing generators and identifies the classes with link homology.
Isomorphisms in the homotopy category, the first Reidemeister move and its disc, isotopies of
the plane, and matchings that no step makes are tested as well.
-/

noncomputable section

namespace KhovanovRozansky.Test

open CategoryTheory MatrixFactorization MvPolynomial

open scoped DirectSum

attribute [local instance] isEmpty_position uniquePosition isEmpty_markVar isEmpty_minimalVar
    isEmpty_dart_circles isEmpty_crossing_circles

variable (n : ℕ)

/-- The homology of an oriented link diagram in one bidegree. -/
abbrev homologyAt (X : Σ P : Diagram.PD, P.Orientation) (i j : ℤ) : ModuleCat ℚ :=
  linkHomology n X.1 X.2 i j

/-- The internal degree of `Xⁿ⁻¹` on a circle. -/
abbrev topDegree : ℤ :=
  2 * ((n - 1 : ℕ) : ℤ) + 1 - n

variable {n} in
/-- The morphism of a homogeneous map: its class up to nonzero factors. -/
abbrev classOf {X Y : Σ P : Diagram.PD, P.Orientation} (f : GradedMap n X Y) :
    homologyObject n X ⟶ homologyObject n Y :=
  Quot.mk _ f

/-- Changes without critical point are assigned no Morse map. -/
theorem not_isMorseMap_isotopy {X Y : Σ P : Diagram.PD, P.Orientation} (L : DiscMatching X Y)
    (f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n) :
    ¬ L.IsMorseMap n .isotopy f ∧ ¬ L.IsMorseMap n .reidemeister f :=
  ⟨fun h => h.2.2.2, fun h => h.2.2.2⟩

/-- Property. A mark has internal degree `2`. -/
theorem hasTridegree_mark_smul {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X)
    (x : m.MarkVar) {ε : ZMod 2} {i j : ℤ} {v : m.Chain n} (h : m.HasTridegree n ε i j v) :
    m.HasTridegree n ε i (j + 2) ((MvPolynomial.X x : MvPolynomial m.MarkVar ℚ) • v) := by
  classical
  intro γ a ha
  rw [Finsupp.smul_apply, smul_eq_mul, support_X_mul, Finset.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  obtain ⟨h1, h2, h3⟩ := h γ b hb
  refine ⟨h1, h2, ?_⟩
  rw [addLeftEmbedding_apply, map_add, Finsupp.degree_single]
  push_cast
  linarith

/-- Comparison. With all of both diagrams inside the disc the morphisms are exactly these maps. -/
theorem isChainMap_iff_allInside {X Y : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X)
    (m' : LinkMarking Y) {p : ZMod 2} {h q : ℤ} {f : m.Chain n →ₗ[ℚ] m'.Chain n} :
    m.IsChainMap n m' p h q f ↔ (allInside m m').IsInsideMap n p h q f :=
  ⟨isInsideMap_allInside n, fun hf => hf.isChainMap⟩

/-- Value. Where all differentials vanish, the morphisms are the linear maps of their degrees. -/
theorem isChainMap_iff_graded {X Y : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X}
    {m' : LinkMarking Y} (hm : ∀ v, m.factorDifferential n v = 0 ∧ m.edgeDifferential n v = 0)
    (hm' : ∀ v, m'.factorDifferential n v = 0 ∧ m'.edgeDifferential n v = 0) {p : ZMod 2}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} : m.IsChainMap n m' p 0 0 f ↔
      ∀ ε i j v, m.HasTridegree n ε i j v → m'.HasTridegree n (ε + p) i j (f v) := by
  simp only [LinkMarking.isChainMap_zero_iff, add_zero]
  exact ⟨fun h => h.1, fun h => ⟨h, fun v => by simp [hm v, hm' (f v)], 0,
    fun ε i j v _ γ a ha => by simp at ha, fun v => by simp [hm v, hm' (f v)]⟩⟩

/-- Value, the source's example of `K_w` for a potential in no variables. Where all differentials
vanish, the isomorphisms are those of graded vector spaces, up to the shift of parity. -/
theorem isHomotopyEquivalence_iff_graded {X Y : Σ P : Diagram.PD, P.Orientation}
    {m : LinkMarking X} {m' : LinkMarking Y}
    (hm : ∀ v, m.factorDifferential n v = 0 ∧ m.edgeDifferential n v = 0)
    (hm' : ∀ v, m'.factorDifferential n v = 0 ∧ m'.edgeDifferential n v = 0)
    {p : ZMod 2} {f : m.Chain n →ₗ[ℚ] m'.Chain n} : m.IsHomotopyEquivalence n m' p f ↔
      (∀ ε i j v, m.HasTridegree n ε i j v → m'.HasTridegree n (ε + p) i j (f v)) ∧
      ∃ g : m'.Chain n →ₗ[ℚ] m.Chain n,
        (∀ ε i j v, m'.HasTridegree n ε i j v → m.HasTridegree n (ε + p) i j (g v)) ∧
        g ∘ₗ f = LinearMap.id ∧ f ∘ₗ g = LinearMap.id := by
  rw [LinkMarking.IsHomotopyEquivalence, isChainMap_iff_graded n hm hm']
  exact and_congr_right fun _ => exists_congr fun g => and_congr (isChainMap_iff_graded n hm' hm)
    (and_congr ((isNullHomotopic_iff_eq_zero n hm).trans (sub_eq_zero (a := g ∘ₗ f)))
      ((isNullHomotopic_iff_eq_zero n hm').trans (sub_eq_zero (a := f ∘ₗ g))))

/-- Comparison. With all of both diagrams inside the disc every morphism of the complexes is local
to it. -/
theorem isLocalMorphism_allInside_iff {X Y : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X}
    {m' : LinkMarking Y} {p : ZMod 2} {h q : ℤ} {f : m.Chain n →ₗ[ℚ] m'.Chain n} :
    (allInside m m').IsLocalMorphism n p h q f ↔ m.IsChainMap n m' p h q f :=
  ⟨fun hf => hf.2.2.2.1.isChainMap, fun hf => ⟨fun _ _ hr => (nomatch hr),
    fun _ hx => absurd rfl hx, fun _ hx => absurd rfl hx, isInsideMap_allInside n hf,
    fun _ _ hx => (nomatch hx)⟩⟩

/-- The source's notion. A morphism that is linear over the part outside the disc is local to the
disc exactly if it is `1 ⊗ F` for one map `F` of the parts inside, linear over the polynomials in the
marks on the boundary of the disc. -/
theorem isLocalMorphism_iff_tensor {X Y : Σ P : Diagram.PD, P.Orientation} {L : DiscMatching X Y}
    (hL : L.MatchesOutside) (hn : 0 < n) {p : ZMod 2} {h q : ℤ}
    {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} (hf : L.IsInsideMap n p h q f) :
    L.IsLocalMorphism n p h q f ↔ IsTensorWithOutside n hL (p, (h : ZMod 2)) f := by
  rw [isTensorWithOutside_iff n hL hn]
  exact ⟨fun h => ⟨hf.1, fun x x' hx => h.2.2.2.2 x x' hx.1 hx.2.1 hx.2.2⟩, fun h =>
    ⟨hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2, hf, fun x x' h₁ h₂ h₃ => h.2 x x' ⟨h₁, h₂, h₃⟩⟩⟩

open Supplements in
/-- The source's notion, the map that a map `F` of one part of the diagram induces. The maps local
to the disc are exactly the `1 ⊗ F` for one morphism `F` of the complexes of the parts inside: these
are the tensor products of the factors there, and `F` has the parity and the degrees of the map and
takes their differentials to each other, up to a homotopy of factorizations. -/
theorem isLocalMorphism_iff_inside {X Y : Σ P : Diagram.PD, P.Orientation} {L : DiscMatching X Y}
    (hL : L.MatchesOutside) (hn : 0 < n) {p : ZMod 2} {h q : ℤ}
    {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} :
    L.IsLocalMorphism n p h q f ↔ ∃! F : DiscMap hL.2.2.1 n,
      (∃ G, (discSource L).IsChainMapWith (discTarget hL.2.2.1) n p h q F G) ∧
        (discSource L).idTensor n (discTarget hL.2.2.1) (outsideOrder L) (p, (h : ZMod 2)) F = f :=
  DiscMatching.isLocalMorphism_iff_existsUnique hL.2.2.1 hL.2.2.2.1 hL.2.2.2.2 hn

/-- Example. The identity is an isomorphism. -/
theorem isHomotopyEquivalence_id {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) :
    m.IsHomotopyEquivalence n m 0 LinearMap.id := by
  refine ⟨isChainMap_id n m, LinearMap.id, isChainMap_id n m, ?_, ?_⟩ <;>
  exact (sub_self (LinearMap.id : m.Chain n →ₗ[ℚ] m.Chain n)).symm ▸ isNullHomotopic_zero n m

/-- Example. The identity is local to every disc, whatever of the diagram is inside. -/
theorem isLocalMorphism_id {X : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X}
    {P : m.Position ≃. m.Position} {M : m.MarkVar ≃. m.MarkVar}
    (hP : ∀ r r', P r = some r' → r = r') (hM : ∀ x x', M x = some x' → x = x')
    (h : DiscMatching.MatchesOutside (X := X) (Y := X) ⟨m, m, P, M⟩) :
    DiscMatching.IsLocalMorphism (X := X) (Y := X) ⟨m, m, P, M⟩ n 0 0 0 LinearMap.id :=
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2, isInsideMap_id n hP hM, fun x x' hx _ _ _ hv =>
    hM x x' hx ▸ hv⟩

/-- Non-example. On the empty diagram the zero map is no isomorphism. -/
theorem not_isHomotopyEquivalence_zero :
    ¬ emptyMarking.IsHomotopyEquivalence n emptyMarking 0 0 := fun h => by
  obtain ⟨-, g, -, h, -⟩ := (isHomotopyEquivalence_iff_graded n (differentials_empty n)
    (differentials_empty n)).1 h
  have h1 := LinearMap.congr_fun h (Finsupp.single (noGen n) 1)
  rw [LinearMap.comp_zero, LinearMap.zero_apply, LinearMap.id_apply] at h1
  exact one_ne_zero (Finsupp.single_eq_zero.1 h1.symm)

/-- Value. The odd generator of the last arc passes that of an earlier one with a sign. -/
theorem arcUp_passes :
    twoCircles.arcUp n ⟨3, by decide +kernel⟩ (Finsupp.single (tgtGen n ![0, 1, 0, 0]) 1) =
      -Finsupp.single (tgtGen n ![0, 1, 0, 1]) 1 := by
  rw [tgtUp n _ 3 rfl _ ⟨3, by decide +kernel⟩ rfl,
    show Function.update (![0, 1, 0, 0] : Fin 4 → Fin 2) 3 1 = ![0, 1, 0, 1] by decide]
  simp [before, Fin.sum_univ_four, paritySign]

/-- Value. For `n = 1` a saddle takes the chain `1` to a nonzero multiple of the difference of
the odd generators of the two new arcs. -/
theorem saddleChainMap_one_base : saddleChainMap 1 0 (Finsupp.single (srcGen 1 fun _ => 0) 1) =
    Finsupp.single (tgtGen 1 ![0, 1, 0, 0]) 1 - Finsupp.single (tgtGen 1 ![0, 0, 0, 1]) 1 := by
  have hC : (C 2⁻¹ : MvPolynomial twoCircles.MarkVar ℚ) + C 2⁻¹ = 1 := by
    rw [← map_add]; norm_num
  simp [saddleChainMap_single, saddleImage, Fintype.sum_prod_type, innerEntry, outerSign,
    paritySign, saddleMatrices, saddlePoly]
  rw [← neg_add', ← Finsupp.single_add, ← Finsupp.single_add, hC]
  abel

/-- Property. A map `dη + ηd` made by a homotopy of cohomological degree `-1` is zero in the
homotopy category; on the kink such a map is the identity on a class of the wide edge. -/
theorem isNullHomotopic_kinkNull : km.IsNullHomotopic 2 kinkNull := by
  refine ⟨kinkHomotopy, 0, ?_, ?_, fun _ _ _ _ _ γ a ha => by simp at ha, fun v => ?_⟩
  · intro ε i j v hv γ a ha
    classical
    simp only [kinkHomotopy, LinearMap.smulRight_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, Finsupp.lapply_apply, MvPolynomial.lcoeff_apply,
      Finsupp.smul_apply, Finsupp.single_apply] at ha
    by_cases hc : coeff (Finsupp.single markA 1) (v (kinkGen (false, .inl 1))) = 0
    · simp [hc] at ha
    split_ifs at ha with hγ
    · rw [MvPolynomial.support_smul_eq hc, MvPolynomial.support_one, Finset.mem_singleton] at ha
      subst ha hγ
      obtain ⟨h1, h2, h3⟩ := hv _ (Finsupp.single markA 1) (MvPolynomial.mem_support_iff.2 hc)
      obtain ⟨p1, p2, p3⟩ := km.degrees_indexEquiv 2 (kinkGen (true, .inl 1))
      obtain ⟨q1, q2, q3⟩ := km.degrees_indexEquiv 2 (kinkGen (false, .inl 1))
      have hu : ∀ {M : Type} [AddCommMonoid M] (f : km.Position → M), ∑ r, f r = f (.inl c0) := by
        intro M _ f
        refine Finset.sum_eq_single _ (fun r _ hr => absurd ?_ hr)
          fun h => absurd (Finset.mem_univ _) h
        rcases r with c | a | q
        · exact congrArg Sum.inl (Subsingleton.elim (α := Fin 1) _ _)
        · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) a)
        · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) q)
      rw [hu] at p1 p2 p3 q1 q2 q3
      have hd : ((Finsupp.single markA 1 : km.MarkVar →₀ ℕ).degree : ℤ) = 1 := by
        rw [Finsupp.degree_single]; rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [← h1]; exact p1.trans (Eq.trans rfl q1.symm)
      · rw [← h2, p2, q2]; rfl
      · rw [← h3, hd, map_zero]
        change pieceDeg _ _ + 2 * ((0 : ℕ) : ℤ) = pieceDeg _ _ + 2 * 1
        rw [p3, q3]
        rfl
    · simp at ha
  · intro v
    rw [kinkHomotopy]
    simp only [LinearMap.smulRight_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      Finsupp.lapply_apply, MvPolynomial.lcoeff_apply, coeff_factorDifferential_kink, zero_smul]
    rw [LinearMap.map_smul_of_tower, factorDifferential_kinkGen_wide, smul_zero]
  · simp [kinkNull]

/-- Property. The basis element of a choice is the tensor product of the chosen ones: its
cohomological degree, parity and internal degree are the sums of theirs. -/
theorem indexEquiv_degrees {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X)
    (γ : m.Index n) :
    let x := m.indexEquiv n γ
    let y r := m.genEquiv n r (γ r)
    x.1 = ∑ r, (y r).1 ∧
      ((m.tensorProduct n).2.X x.1).parity x.2 = ∑ r, ((m.factor n r).2.X (y r).1).parity (y r).2 ∧
      ((m.tensorProduct n).2.X x.1).deg x.2 = ∑ r, ((m.factor n r).2.X (y r).1).deg (y r).2 := by
  obtain ⟨h₁, h₂, h₃⟩ := m.degrees_indexEquiv n γ
  exact ⟨h₂.trans (Finset.sum_congr rfl fun r _ => (m.factor_coordinates n r _).2.2.1.symm),
    h₁.trans (Finset.sum_congr rfl fun r _ => (m.factor_coordinates n r _).2.2.2.1.symm),
    h₃.trans (Finset.sum_congr rfl fun r _ => (m.factor_coordinates n r _).2.2.2.2.symm)⟩

/-- Property. The differential of the factorizations on the basis element of a choice is the sum of
those on the chosen elements, each with the sign of the odd elements before it. -/
theorem factorDifferential_choice {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X)
    (γ : m.Index n) :
    m.factorDifferential n (Finsupp.single γ 1) =
      ∑ r, paritySign (∑ s, if m.positionEquiv s < m.positionEquiv r then
          LinkMarking.genParity n (m.kind s) (γ s) else 0) •
        let y := m.genEquiv n r (γ r)
        let M := (m.factor n r).2.X y.1
        Finsupp.mapDomain (fun g => Function.update γ r ((m.genEquiv n r).symm ⟨y.1, g⟩))
          (M.basis.repr (M.d (M.basis y.2))) := by
  rw [m.factorDifferential_single]
  refine Finset.sum_congr rfl fun r _ => congrArg (_ • ·) ?_
  have h := congrArg (Finsupp.mapDomain fun x => Function.update γ r ((m.genEquiv n r).symm x))
    (m.factor_coordinates n r (γ r)).1
  rw [pieceD_single, Finsupp.mapDomain_finsetSum] at h
  refine Eq.trans ?_ (h.symm.trans Finsupp.mapDomain_comp.symm)
  exact Finset.sum_congr rfl fun g _ => by rw [Finsupp.mapDomain_single, Equiv.symm_apply_apply]

/-- Property. The differential of the complex on the basis element of a choice is the sum of those
on the chosen elements, each with the sign of the cohomological degrees before it. -/
theorem edgeDifferential_choice {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X)
    (γ : m.Index n) :
    m.edgeDifferential n (Finsupp.single γ 1) =
      ∑ r, ((∑ s, if m.positionEquiv s < m.positionEquiv r then
          LinkMarking.genHeight n (m.kind s) (γ s) else 0).negOnePow : ℤ) •
        let y := m.genEquiv n r (γ r)
        let K := (m.factor n r).2
        Finsupp.mapDomain (fun g => Function.update γ r ((m.genEquiv n r).symm ⟨y.1 + 1, g⟩))
          ((K.X (y.1 + 1)).basis.repr ((K.d y.1 (y.1 + 1)).1 ((K.X y.1).basis y.2))) := by
  rw [m.edgeDifferential_single]
  refine Finset.sum_congr rfl fun r _ => congrArg (_ • ·) ?_
  have h := congrArg (Finsupp.mapDomain fun x => Function.update γ r ((m.genEquiv n r).symm x))
    (m.factor_coordinates n r (γ r)).2.1
  rw [pieceE_single, Finsupp.mapDomain_finsetSum] at h
  refine Eq.trans ?_ (h.symm.trans Finsupp.mapDomain_comp.symm)
  exact Finset.sum_congr rfl fun g _ => by rw [Finsupp.mapDomain_single, Equiv.symm_apply_apply]

/-- Value. `C(D)` is free over the polynomials in the marks, of rank `8` to the number of crossings,
`2` to that of arcs and `n` to that of circles: `8³ · 2²` for three crossings and two arcs, the
source's example. -/
theorem card_basis {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) :
    Nat.card (Σ i, ((m.tensorProduct n).2.X i).Gen) =
      8 ^ X.1.numCrossings * (2 ^ m.linkArcs.length * n ^ m.marklessLoops.length) := by
  have h (k : ℕ) (T : Type) (c : ℕ) (hc : Nat.card T = c) : Nat.card (Fin k → T) = c ^ k := by
    rw [Nat.card_fun, hc, Nat.card_fin]
  rw [← Nat.card_congr (m.indexEquiv n), Nat.card_congr (Equiv.sumPiEquivProdPi _), Nat.card_prod,
    Nat.card_congr (Equiv.sumPiEquivProdPi _), Nat.card_prod]
  exact congrArg₂ (· * ·) (h _ (Bool × (Fin 2 ⊕ Fin 2)) 8 (by simp)) (congrArg₂ (· * ·)
    (h _ (Fin 2) 2 (by simp)) (h _ (Fin n) n (by simp)))

/-- Value. On the circle with one mark `1` is even of degree `0`, the generator of the arc odd of
internal degree `1 - n`. -/
theorem indexEquiv_arc (b : Fin 2) :
    let x := oneMark.indexEquiv n (arcGen n b)
    x.1 = 0 ∧ ((oneMark.tensorProduct n).2.X x.1).parity x.2 = ((b : ℕ) : ZMod 2) ∧
      ((oneMark.tensorProduct n).2.X x.1).deg x.2 = if b = 0 then 0 else 1 - (n : ℤ) := by
  obtain ⟨h₁, h₂, h₃⟩ := oneMark.degrees_indexEquiv n (arcGen n b)
  rw [Fintype.sum_unique] at h₁ h₂ h₃
  refine ⟨h₂, h₁, h₃.trans ?_⟩
  fin_cases b
  · rfl
  · exact (show (n : ℤ) + 1 - 2 * n = 1 - n by ring)

/-- The internal degree of the basis element of the choice `g` at the crossing of a kink. -/
abbrev crossingDeg (s : Bool) (g : Bool × (Fin 2 ⊕ Fin 2)) : ℤ :=
  let m := minimalMarking (kinks s)
  let x := m.indexEquiv n (crossingGen n s g)
  ((m.tensorProduct n).2.X x.1).deg x.2

/-- Value. The internal degrees at a crossing, with the shifts of the source. At a positive one,
here the kink of writhe `-1`, they are those of `C(Γ⁰)`, which are `0`, `2 - 2n` and `1 - n`, `1
- n`, raised by `1 - n`, and those of `C(Γ¹)`, which are `-1`, `3 - 2n` and `-n`, `2 - n`,
lowered by `n`; at a negative one raised by `n - 1` and by `n`. -/
theorem crossingDeg_values (i : Fin 2) :
    crossingDeg n false (false, .inl i) = ![0, 2 - 2 * (n : ℤ)] i + (1 - n) ∧
      crossingDeg n false (false, .inr i) = 1 - (n : ℤ) + (1 - n) ∧
      crossingDeg n false (true, .inl i) = ![-1, 3 - 2 * (n : ℤ)] i - n ∧
      crossingDeg n false (true, .inr i) = ![-(n : ℤ), 2 - n] i - n ∧
      crossingDeg n true (false, .inl i) = ![0, 2 - 2 * (n : ℤ)] i + (n - 1) ∧
      crossingDeg n true (false, .inr i) = 1 - (n : ℤ) + (n - 1) ∧
      crossingDeg n true (true, .inl i) = ![-1, 3 - 2 * (n : ℤ)] i + n ∧
      crossingDeg n true (true, .inr i) = ![-(n : ℤ), 2 - n] i + n := by
  have key : ∀ s (g : Bool × (Fin 2 ⊕ Fin 2)), crossingDeg n s g =
      LinkMarking.genDeg n (.inl !s) g := by
    rintro (_ | _) g <;>
    · refine (LinkMarking.degrees_indexEquiv _ n _).2.2.trans
        ((Finset.sum_eq_single (Sum.inl (⟨0, by decide⟩ : Fin 1)) ?_ (by simp)).trans rfl)
      rintro (c | a | q) - hne
      · exact (hne (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) _ _))).elim
      · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) a)
      · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) q)
  simp only [key]
  fin_cases i <;> simp [LinkMarking.genDeg, factorGenDeg] <;> ring_nf <;> simp

/-- Value. On the circle without marks the choice `k` is `Xᵏ` in `A⟨1⟩`: cohomological degree
`0`, odd, internal degree `2k + 1 - n`. -/
theorem indexEquiv_circle (k : Fin n) :
    let m := minimalMarking (circles 1)
    let x := m.indexEquiv n (circleGen n k)
    x.1 = 0 ∧ ((m.tensorProduct n).2.X x.1).parity x.2 = 1 ∧
      ((m.tensorProduct n).2.X x.1).deg x.2 = 2 * ((k : ℕ) : ℤ) + 1 - n :=
  degrees_circleGen n k

/-- Value. The oriented resolution of a crossing is in degree `0`.  The wide edge is in degree `1`
at a crossing that is positive in the convention of Khovanov and Rozansky, here that of the kink
with writhe `-1`, and in degree `-1` at the other kink. -/
theorem indexEquiv_kink (i : Fin 2 ⊕ Fin 2) :
    (∀ s, ((minimalMarking (kinks s)).indexEquiv n (crossingGen n s (false, i))).1 = 0) ∧
      ((minimalMarking (kinks true)).indexEquiv n (crossingGen n true (true, i))).1 = -1 ∧
      ((minimalMarking (kinks false)).indexEquiv n (crossingGen n false (true, i))).1 = 1 :=
  ⟨fun s => by cases s <;> rfl, rfl, rfl⟩

/-- Property. A chain represents one class, and the classes represented are linear in it. -/
theorem represents_linear {X : Σ P : Diagram.PD, P.Orientation} {ε : ZMod 2} {i j : ℤ}
    {v w : (minimalMarking X).Chain n} {z z' : homologyAt n X i j}
    (h : Represents n X ε i j v z) (h' : Represents n X ε i j w z') (r : ℚ) :
    Represents n X ε i j (v + r • w) (z + r • z') ∧
      ∀ z'', Represents n X ε i j v z'' → z'' = z :=
  ⟨h.add (h'.smul r), fun _ h'' => h''.eq h⟩

/-- Property. Every class is a sum of classes of the two parities that cycles represent. -/
theorem exists_represents_pair {X : Σ P : Diagram.PD, P.Orientation} {i j : ℤ}
    (z : homologyAt n X i j) :
    ∃ v w z₀ z₁, (minimalMarking X).IsCycle n 0 i j v ∧ Represents n X 0 i j v z₀ ∧
      (minimalMarking X).IsCycle n 1 i j w ∧ Represents n X 1 i j w z₁ ∧ z = z₀ + z₁ :=
  exists_isCycle_add n z

/-- Value. On the circle the power `Xᵏ`, `k < n`, represents a nonzero class of odd parity in
`Hₙ^{0, 2k+1-n}`. -/
theorem represents_circle (k : Fin n) :
    ∃ z, z ≠ 0 ∧ Represents n (circles 1) 1 0 (2 * ((k : ℕ) : ℤ) + 1 - n)
      (Finsupp.single (circleGen n k) 1) z := by
  refine exists_represents_ne_zero n ⟨hasTridegree_circleGen n k,
    (differentials_minimal n le_rfl _).1, by
      rw [(differentials_minimal n le_rfl _).2]; exact zero_mem _⟩ (fun v hv => ?_) ?_
  · by_cases h : v = 0
    · exact ⟨0, by rw [h, zero_smul]⟩
    · obtain ⟨k', c, -, -, hj, rfl⟩ := eq_smul_circleGen n hv h
      obtain rfl : k' = k := Fin.ext (by omega)
      exact ⟨c, rfl⟩
  · exact (finite_and_finrank_homology_complex_of_loops_eq_one (circles 1).1
      (linkOrientation _ (circles 1).2) rfl rfl n (fun _ => false) _ 1 _ _ rfl 0).2.trans
      (if_pos ⟨rfl, rfl, k, k.isLt, rfl⟩)

/-- Non-example. A power of `X` represents no class in another internal degree. -/
theorem not_represents_circle (k : Fin n) {j : ℤ} (hj : j ≠ 2 * ((k : ℕ) : ℤ) + 1 - n)
    (z : homologyAt n (circles 1) 0 j) :
    ¬ Represents n (circles 1) 1 0 j (Finsupp.single (circleGen n k) 1) z := by
  rintro ⟨hx, -⟩
  have hd : (minimalMarking (circles 1)).IsInDegree n 0 (Finsupp.single (circleGen n k) 1) :=
    (hasTridegree_circleGen n k).isInDegree
  have h := hasTridegree_of_linkCoordinates hd hx.2
  classical
  obtain ⟨-, -, h3⟩ := h (circleGen n k) 0 (by simp)
  rw [(indexEquiv_circle n k).2.2] at h3
  simp at h3
  exact hj h3.symm

/-- Value. On the empty diagram `1` represents a nonzero class in `Hₙ^{0,0}`. -/
theorem represents_empty :
    ∃ z, z ≠ 0 ∧ Represents n (circles 0) 0 0 0 (Finsupp.single (emptyGen n) 1) z :=
  exists_represents_ne_zero n ⟨hasTridegree_emptyGen n,
      (differentials_minimal n zero_le_one _).1, by
        rw [(differentials_minimal n zero_le_one _).2]; exact zero_mem _⟩
    (fun v _ => ⟨_, eq_smul_emptyGen n v⟩)
    ((finite_and_finrank_homology_complex_of_loops_eq_zero (circles 0).1
      (linkOrientation _ (circles 0).2) rfl rfl n (fun _ => false) _ 0 0 _ rfl 0).2.trans
      (if_pos ⟨rfl, rfl, rfl⟩))

/-- The term in degree zero of the complex of the empty diagram. -/
abbrev emptyTerm :=
  ((complex n (TangleB.PD.ofLinkCode (circles 0).1) (linkOrientation (circles 0).1 (circles 0).2)
    (minimalMarking (circles 0)) (fun _ => false)
    (fun p => p.elim (fun i => i.elim0) fun i => i.elim0)).X 0).as

/-- The coordinate of the chain `1` is `1`. -/
theorem linkCoordinates_emptyGen (g : (emptyTerm n).Gen) :
    linkCoordinates n (circles 0) 0 (Finsupp.single (emptyGen n) 1) g = 1 := by
  have hr : ∀ g', (((minimalMarking (circles 0)).tensorProduct n).2.X 0).basis.repr
      ((minimalMarking (circles 0)).element n 0 (Finsupp.single (emptyGen n) 1)) g' = 1 := by
    intro g'
    rw [LinkMarking.element, Module.Basis.repr_symm_apply, Module.Basis.repr_linearCombination]
    exact (congrArg _ (eq_emptyGen n _)).trans Finsupp.single_eq_same
  have : g.2 = 0 := Subsingleton.elim _ _
  unfold linkCoordinates
  rw [Finsupp.mapRange_apply, MvPolynomial.constantCoeff_eq]
  refine (congrArg (MvPolynomial.coeff 0) (restrictBasis_repr _ _ _ g.1 g.2)).trans
    ((coeff_splitVariables _ _ _ _ _).trans ?_)
  rw [Finsupp.mapDomain_zero, add_zero, this, Finsupp.mapDomain_zero]
  exact (congrArg (MvPolynomial.coeff 0) (hr g.1)).trans coeff_zero_one

/-- Value. On the empty diagram the chain `1` represents one class, that of the cocycle `1`, which is
not zero. -/
theorem represents_empty_iff :
    ∃ (y : ↥(LinearMap.ker (emptyTerm n).dBar ⊓ (emptyTerm n).homogeneousPart 0 0))
      (c : (linkComplex n (circles 0).1 (circles 0).2 0 0).cycles 0), (∀ g, y.1 g = 1) ∧
      ((linkComplex n (circles 0).1 (circles 0).2 0 0).iCycles 0).hom c =
        (emptyTerm n).cohomologyClass 0 0 y ∧
      ((linkComplex n (circles 0).1 (circles 0).2 0 0).homologyπ 0).hom c ≠ 0 ∧
      ∀ z, Represents n (circles 0) 0 0 0 (Finsupp.single (emptyGen n) 1) z ↔
        z = (((linkComplex n (circles 0).1 (circles 0).2 0 0).homologyπ 0).hom c, 0) := by
  obtain ⟨z, hz, h⟩ := represents_empty n
  obtain ⟨hx, c, hc, rfl⟩ := id h
  exact ⟨⟨_, hx⟩, c, linkCoordinates_emptyGen n, hc,
    fun h0 => hz ((congrArg _ h0).trans (map_zero _)), fun z => ⟨fun h' => h'.eq h, fun e => e ▸ h⟩⟩

/-- Value. The arc of the circle with one mark closes it. -/
theorem isClosingArc_theArc : oneMark.IsClosingArc theArc :=
  theArc_isClosingArc

/-- Property. Erasing the marks is a map of complexes: it commutes with both differentials. -/
theorem forget_differentials {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X)
    (hm : ∀ l, 0 < m.loopMarks l) (v : m.Chain n) :
    m.forget n (m.factorDifferential n v) =
        (minimalMarking X).factorDifferential n (m.forget n v) ∧
      m.forget n (m.edgeDifferential n v) =
        (minimalMarking X).edgeDifferential n (m.forget n v) :=
  ⟨LinkMarking.forget_factorDifferential hm v, LinkMarking.forget_edgeDifferential hm v⟩

/-- Property. A map of marked complexes induces at most one map of homology. -/
theorem induces_unique {X Y : Σ P : Diagram.PD, P.Orientation} {L : DiscMatching X Y}
    {p : ZMod 2} {q : ℤ} {g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}
    {f f' : totalHomology n X →ₗ[ℚ] totalHomology n Y} (hm : ∀ l, 0 < L.marking.loopMarks l)
    (h : L.Induces n p 0 q g f) (h' : L.Induces n p 0 q g f') : f' = f := by
  simpa using (induces_smul_iff n hm h 1 f').1 (by rwa [one_smul])

/-- The birth matching is made by every birth step, the death matching by every death step. -/
theorem isMadeBy_birth_death :
    (∀ s : Knot.MovieStep (circles 0) (circles 1), s.kind = .birth → birthMatching.IsMadeBy s) ∧
      ∀ s : Knot.MovieStep (circles 1) (circles 0), s.kind = .death → deathMatching.IsMadeBy s := by
  have hc : Nat.card (circles 0).1.Crossing = 0 ∧ Nat.card (circles 1).1.Crossing = 0 :=
    ⟨Nat.card_fin 0, Nat.card_fin 0⟩
  have ha : Nat.card (Fin emptyMarking.linkArcs.length) = 0 ∧
      Nat.card (Fin oneMark.linkArcs.length) = 1 :=
    ⟨(Nat.card_fin _).trans (by decide +kernel), (Nat.card_fin _).trans (by decide +kernel)⟩
  have hm : Nat.card emptyMarking.MarkVar = 0 ∧ Nat.card oneMark.MarkVar = 1 := by
    refine ⟨Nat.card_of_isEmpty, ?_⟩
    have : Unique oneMark.MarkVar := ⟨⟨theMark⟩, mark_eq⟩
    exact Nat.card_unique
  have h₀ : ∀ {B C : Type} (P : emptyMarking.Position ≃. B) (M : emptyMarking.MarkVar ≃. C),
      Nat.card {x : (circles 0).1.Crossing // P (.inl x) = none} = 0 ∧
        Nat.card {x : Fin emptyMarking.linkArcs.length // P (.inr (.inl x)) = none} = 0 ∧
        Nat.card {x // M x = none} = 0 := by
    intro B C P M
    have : IsEmpty (Fin emptyMarking.linkArcs.length) :=
      ⟨fun a => (IsEmpty.false (α := emptyMarking.Position) (.inr (.inl a))).elim⟩
    have : IsEmpty (circles 0).1.Crossing := Fin.isEmpty'
    exact ⟨Nat.card_of_isEmpty, Nat.card_of_isEmpty, Nat.card_of_isEmpty⟩
  have h₁ : ∀ {B C : Type} (P : oneMark.Position ≃. B) (M : oneMark.MarkVar ≃. C),
      P = ⊥ → M = ⊥ →
      Nat.card {x : (circles 1).1.Crossing // P (.inl x) = none} = 0 ∧
        Nat.card {x : Fin oneMark.linkArcs.length // P (.inr (.inl x)) = none} = 1 ∧
        Nat.card {x // M x = none} = 1 := by
    intro B C P M hP hM
    have : IsEmpty (circles 1).1.Crossing := Fin.isEmpty'
    refine ⟨Nat.card_of_isEmpty, ?_, (card_none M hM).trans hm.2⟩
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun x => by rw [hP]; rfl)]
    exact ha.2
  refine ⟨fun s hs => ⟨fun l => l.elim0, fun _ => one_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun s hs => ⟨fun _ => one_pos, fun l => l.elim0, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  any_goals exact fun (d : Diagram.PD.Dart _) => (show Fin 0 from d.1).elim0
  any_goals exact fun x h => absurd rfl h
  any_goals exact fun r r' (h : r' ∈ (none : Option _)) => nomatch h
  · rw [hs]
    exact ⟨h₀ _ _, h₁ _ _ rfl rfl⟩
  · rw [hs]
    exact ⟨h₁ _ _ rfl rfl, h₀ _ _⟩

/-- The unit maps are exactly `ι` and `-ι`. -/
theorem isMorseMap_birth_iff
    (f : emptyMarking.Chain n →ₗ[ℚ] oneMark.Chain n) :
    birthMatching.IsMorseMap n .birth f ↔ ∃ c : ℚ, (c = 1 ∨ c = -1) ∧ f = c • unitMap n := by
  constructor
  · rintro ⟨-, -, -, -, j, x, c, -, -, -, hc, h⟩
    refine ⟨c, hc, LinearMap.ext fun v => ?_⟩
    have hj : j = theArc := by
      exact Sum.inl_injective (Sum.inr_injective (position_eq (.inr (.inl j))))
    rw [chain_empty_eq n v, map_smul, map_smul, LinearMap.smul_apply, unitMap_single,
      h _ _ (isBase_noGen n) (isBase_arcGen_zero n), hj, arcUp_single]
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨hout, hshape⟩ := matchesOutside_of_isMadeBy (isMadeBy_birth_death.1
      (.birth, fun _ _ => False, fun _ _ => False, fun _ _ => False, fun _ _ => False) rfl)
    refine ⟨hout, hshape, by simpa [stepEulerCharacteristic] using
      (isInsideMap_unitMap n c).isChainMap,
      ⟨fun x => isEmptyElim x, fun r => isEmptyElim r⟩, theArc, theMark, c, rfl, rfl,
      Prod.ext (mark_eq _) (mark_eq _), hc,
      fun γ γ' _ hγ' => ?_⟩
    rw [eq_noGen n γ, eq_zero_of_isBase n hγ', LinearMap.smul_apply, unitMap_single, arcUp_single]

/-- The trace maps are exactly the coefficient of `xⁿ⁻¹` times `±1 / (n + 1)`. -/
theorem isMorseMap_death_iff (hn : 0 < n)
    (f : oneMark.Chain n →ₗ[ℚ] emptyMarking.Chain n) :
    deathMatching.IsMorseMap n .death f ↔
      ∃ ζ : ℚ, (ζ * ((n : ℚ) + 1) = 1 ∨ ζ * ((n : ℚ) + 1) = -1) ∧ f = ζ • traceMap n := by
  constructor
  · rintro ⟨-, -, -, -, j, x, ζ, -, -, -, hζ, h⟩
    obtain rfl : j = theArc := Sum.inl_injective (Sum.inr_injective (position_eq (.inr (.inl j))))
    obtain rfl : x = theMark := mark_eq x
    refine ⟨ζ, hζ, hom_ext_oneMark n fun b k => ?_⟩
    obtain ⟨hk₀, hk₁⟩ := h _ _ (isBase_arcGen_zero n) (isBase_noGen n) k
    have hk₁' : f (Finsupp.single (arcGen n 1) (X theMark ^ k)) =
        if k + 1 = n then ζ • Finsupp.single (noGen n) 1 else 0 :=
      (congrArg f (arcUp_single n _)).symm.trans hk₁
    rw [LinearMap.smul_apply, traceMap_single n b k hn]
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · simpa using hk₀
    · rw [hk₁']
      split_ifs <;> simp_all
  · rintro ⟨ζ, hζ, rfl⟩
    obtain ⟨hout, hshape⟩ := matchesOutside_of_isMadeBy (isMadeBy_birth_death.2
      (.death, fun _ _ => False, fun _ _ => False, fun _ _ => False, fun _ _ => False) rfl)
    refine ⟨hout, hshape, by simpa [stepEulerCharacteristic] using
      (isInsideMap_traceMap n hn ζ).isChainMap,
      ⟨fun x x' hx => by simp at hx, fun r r' hr => by simp at hr⟩, theArc, theMark, ζ,
      rfl, rfl, Prod.ext (mark_eq _) (mark_eq _), hζ, fun γ γ' hγ _ k => ?_⟩
    obtain rfl := eq_zero_of_isBase n hγ
    obtain rfl := eq_noGen n γ'
    refine ⟨?_, ?_⟩
    · rw [LinearMap.smul_apply, traceMap_single n 0 k hn]; simp
    · rw [arcUp_single, LinearMap.smul_apply, traceMap_single n 1 k hn]
      split_ifs with h₁ h₂ <;> simp_all

/-- Comparison. On the polynomials in the mark a death map is the trace `ε` of the algebra
`ℚ[X]/(Xⁿ)` for `ζ = ±1 / (n + 1)`. -/
theorem isMorseMap_death_eq_trace (hn : 0 < n) {f : oneMark.Chain n →ₗ[ℚ] emptyMarking.Chain n}
    (hf : deathMatching.IsMorseMap n .death f) :
    ∃ ζ : ℚ, (ζ * ((n : ℚ) + 1) = 1 ∨ ζ * ((n : ℚ) + 1) = -1) ∧ ∀ p : Polynomial ℚ,
      f (Finsupp.single (arcGen n 1) (Polynomial.aeval (X theMark) p)) =
        CohomologyRing.trace n ζ (AdjoinRoot.mk (Polynomial.X ^ n : Polynomial ℚ) p) •
          Finsupp.single (noGen n) 1 := by
  obtain ⟨ζ, hζ, rfl⟩ := (isMorseMap_death_iff n hn f).1 hf
  refine ⟨ζ, hζ, fun p => ?_⟩
  have htr : CohomologyRing.trace n ζ (AdjoinRoot.mk (Polynomial.X ^ n : Polynomial ℚ) p) =
      ζ * p.coeff (n - 1) := by
    change ζ * (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow n)
      (AdjoinRoot.mk _ p)).coeff (n - 1) = _
    rw [AdjoinRoot.modByMonicHom_mk]
    conv_rhs => rw [← Polynomial.modByMonic_add_div p (Polynomial.X ^ n : Polynomial ℚ),
      Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', if_neg (by omega : ¬ n ≤ n - 1), add_zero]
  rw [htr, mul_smul, LinearMap.smul_apply]
  congr 1
  clear htr
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Finsupp.single_add, map_add, hp, hq, Polynomial.coeff_add, add_smul]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, ← Algebra.smul_def, ← Finsupp.smul_single, map_smul,
      traceMap_single n 1 k hn, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k + 1 = n
    · rw [if_pos ⟨rfl, hk⟩, if_pos (by omega)]
    · rw [if_neg (fun h => hk h.2), if_neg (by omega), smul_zero, zero_smul]

/-- Non-example. The zero map is neither `ι` nor `ε`. -/
theorem not_isMorseMap_zero (hn : 0 < n) :
    ¬ birthMatching.IsMorseMap n .birth 0 ∧ ¬ deathMatching.IsMorseMap n .death 0 := by
  constructor
  · rw [isMorseMap_birth_iff]
    rintro ⟨c, hc', h⟩
    have hc := ne_zero_of_sign hc'
    have := LinearMap.congr_fun h (Finsupp.single (noGen n) 1)
    rw [LinearMap.smul_apply, unitMap_single, LinearMap.zero_apply, eq_comm, Finsupp.smul_single,
      Finsupp.single_eq_zero] at this
    simp [smul_eq_C_mul, hc] at this
  · rw [isMorseMap_death_iff n hn]
    rintro ⟨c, hc', h⟩
    have hc := ne_zero_of_trace n hc'
    have := LinearMap.congr_fun h (Finsupp.single (arcGen n 1) (X theMark ^ (n - 1)))
    rw [LinearMap.smul_apply, traceMap_single n 1 _ hn, if_pos ⟨rfl, by omega⟩,
      LinearMap.zero_apply, eq_comm, Finsupp.smul_single, Finsupp.single_eq_zero] at this
    simp [smul_eq_C_mul, hc] at this

/-- Property. Each Morse map is fixed up to sign and not merely up to a factor: twice `ι` and the
trace with `ζ = 1` are no Morse maps. -/
theorem not_isMorseMap_rescaled (hn : 0 < n) :
    ¬ birthMatching.IsMorseMap n .birth ((2 : ℚ) • unitMap n) ∧
      ¬ deathMatching.IsMorseMap n .death (traceMap n) := by
  constructor
  · rw [isMorseMap_birth_iff]
    rintro ⟨c, hc, h⟩
    have := DFunLike.congr_fun (LinearMap.congr_fun h (Finsupp.single (noGen n) 1)) (arcGen n 1)
    simp [unitMap_single, smul_eq_C_mul] at this
    rcases hc with rfl | rfl <;> norm_num at this
  · rw [isMorseMap_death_iff n hn]
    rintro ⟨c, hc, h⟩
    have := DFunLike.congr_fun (LinearMap.congr_fun h
      (Finsupp.single (arcGen n 1) (X theMark ^ (n - 1)))) (noGen n)
    simp [traceMap_single n 1 _ hn, show n - 1 + 1 = n by omega, smul_eq_C_mul] at this
    have h1 : c = 1 := by simpa using (congrArg MvPolynomial.constantCoeff this).symm
    subst h1
    have : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    rcases hc with h | h <;> linarith

/-- Value. The birth and death of one circle, the sphere, give zero for `n ≥ 2`. -/
theorem trace_comp_unit {f : emptyMarking.Chain n →ₗ[ℚ] oneMark.Chain n}
    {g : oneMark.Chain n →ₗ[ℚ] emptyMarking.Chain n} (hn : 1 < n)
    (hf : birthMatching.IsMorseMap n .birth f) (hg : deathMatching.IsMorseMap n .death g) :
    g ∘ₗ f = 0 := by
  obtain ⟨c, -, rfl⟩ := (isMorseMap_birth_iff n f).1 hf
  obtain ⟨ζ, -, rfl⟩ := (isMorseMap_death_iff n (by omega) g).1 hg
  refine LinearMap.ext fun v => ?_
  rw [chain_empty_eq n v, map_smul]
  have h := traceMap_single n 1 0 (by omega)
  rw [pow_zero, if_neg (by omega)] at h
  simp [unitMap_single, h, -Finsupp.smul_single]

/-- Value. For `n = 1` the sphere is nonzero. -/
theorem trace_comp_unit_one :
    traceMap 1 (unitMap 1 (Finsupp.single (noGen 1) 1)) = Finsupp.single (noGen 1) 1 := by
  have h := traceMap_single 1 1 0 one_pos
  rw [pow_zero, if_pos ⟨rfl, rfl⟩] at h
  rw [unitMap_single, h]

/-- Non-example. The identity of the empty diagram has internal degree `0`, not `1`. -/
theorem not_isChainMap_id_shift :
    ¬ emptyMarking.IsChainMap n emptyMarking 0 0 1 LinearMap.id := by
  rintro ⟨K, hhom, -⟩
  have h := (hhom 0 0 0 _ (hasTridegree_noGen n) (noGen n) 0 (by simp)).2.2
  have h0 := (hasTridegree_noGen n (noGen n) 0 (by simp)).2.2
  exact absurd (h.symm.trans h0) (by norm_num)

/-- Non-example. The coefficient of `xⁿ` on the arc does not commute with the factorizations, so
it is no morphism of any degree. -/
theorem not_isChainMap_coeff (q : ℤ) : ¬ oneMark.IsChainMap n emptyMarking 1 0 q
    (((MvPolynomial.lcoeff ℚ (Finsupp.single theMark n)).restrictScalars ℚ ∘ₗ
      Finsupp.lapply (arcGen n 1)).smulRight
        (Finsupp.single (noGen n) 1 : emptyMarking.Chain n)) := by
  classical
  rintro ⟨-, -, -, hfac, -⟩
  have h : oneMark.factorDifferential n (Finsupp.single (arcGen n 0) 1) (arcGen n 1) =
      (n + 1 : ℕ) • X theMark ^ n := by
    rw [LinkMarking.factorDifferential_single, Fintype.sum_unique, Finsupp.smul_apply,
      Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_zero fun s _ => if_neg (by rw [position_eq s]; exact lt_irrefl _)]
    have hu : ∀ b : Fin 2, Function.update (arcGen n (0 : Fin 2)) (.inr (.inl theArc)) b =
        arcGen n b := fun b =>
      (eq_arcGen n _).trans (congrArg (arcGen n) (Function.update_self _ _ _))
    have hy : (oneMark.linkArcs.get theArc).1 = theMark := mark_eq _
    have hz : (oneMark.linkArcs.get theArc).2 = theMark := mark_eq _
    rw [List.get_eq_getElem] at hy hz
    refine (congrArg (paritySign 0 • ·) (Finset.sum_eq_single (ι := Fin 2) (1 : Fin 2)
      (fun b _ hb => ?_) fun h => absurd (Finset.mem_univ _) h)).trans ?_
    · exact (congrArg (fun g => Finsupp.single g _ (arcGen n 1)) (hu b)).trans
        (Finsupp.single_eq_of_ne fun e => hb (congrFun e (.inr (.inl theArc))).symm)
    · refine (congrArg (fun g => paritySign 0 • Finsupp.single g _ (arcGen n 1)) (hu 1)).trans ?_
      rw [Finsupp.single_eq_same]
      show paritySign (0 : ZMod 2) • oneMark.dEntry n (.inr (.inl theArc)) (1 : Fin 2)
        (0 : Fin 2) = _
      simp [LinkMarking.dEntry, hy, hz, arcPoly, ← pow_add, paritySign]
      rw [Finset.sum_congr rfl fun i hi => by
        rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]]
      simp
  have e := DFunLike.congr_fun (hfac (Finsupp.single (arcGen n 0) 1)) (noGen n)
  rw [(differentials_empty n _).1, LinearMap.smulRight_apply, LinearMap.comp_apply] at e
  have e' := congrArg constantCoeff e
  simp [h, paritySign] at e'
  rw [show ((n : MvPolynomial oneMark.MarkVar ℚ) + 1) = C ((n : ℚ) + 1) by simp,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow, if_pos rfl, mul_one] at e'
  exact Nat.cast_add_one_ne_zero n e'

/-- Non-example. The projection to the wide edge of the kink commutes with the factorizations, but
with the differential of the complex it does not even commute up to homotopy: it is no morphism. -/
theorem not_isChainMap_wideProjection : ¬ km.IsChainMap 2 km 0 0 0 wideProjection := by
  intro hc
  obtain ⟨-, -, K, -, h⟩ := LinkMarking.isChainMap_zero_iff.1 hc
  have e := congrArg (fun w : km.Chain 2 =>
    coeff (Finsupp.single markA 1) (w (kinkGen (false, .inl 1))))
    (h (Finsupp.single (kinkGen (true, .inl 1)) 1))
  change coeff _ ((km.edgeDifferential 2 (wideProjection _) -
    wideProjection (km.edgeDifferential 2 _)) _) = coeff _ ((km.factorDifferential 2 (K _) +
    paritySign 0 • K (km.factorDifferential 2 _)) _) at e
  rw [factorDifferential_kinkGen_wide, map_zero, smul_zero, add_zero,
    coeff_factorDifferential_kink] at e
  have hp : wideProjection (Finsupp.single (kinkGen (true, .inl 1)) 1) =
      Finsupp.single (kinkGen (true, .inl 1)) 1 := by
    simp [wideProjection, height_kinkGen]
  rw [Finsupp.sub_apply, hp, wideProjection_apply, height_kinkGen, if_neg (by simp),
    edgeDifferential_kinkGen_wide, Finsupp.single_eq_same, sub_zero] at e
  have hB : coeff (Finsupp.single markA 1) (X markA - X markB : MvPolynomial km.MarkVar ℚ) = 1 := by
    classical
    rw [coeff_sub, coeff_X, coeff_X, if_pos rfl,
      if_neg (by simpa [Finsupp.single_eq_single_iff] using markB_ne_markA), sub_zero]
  exact one_ne_zero (hB.symm.trans e)

/-- Example. A morphism need commute with the differential of the complex only up to homotopy:
this map of the kink is one, and the two composites differ. -/
theorem isChainMap_kinkShift : km.IsChainMap 2 km 0 0 2 kinkShift ∧
    (km.edgeDifferential 2).restrictScalars ℚ ∘ₗ kinkShift ≠
      kinkShift ∘ₗ (km.edgeDifferential 2).restrictScalars ℚ := by
  classical
  have happ : ∀ v, kinkShift v = coeff 0 (v (kinkGen (true, .inl 1))) •
      km.factorDifferential 2 (Finsupp.single (kinkGen (true, .inr 0)) 1) := fun v => rfl
  have he : ∀ v, coeff 0 (km.edgeDifferential 2 v (kinkGen (true, .inl 1))) = 0 := fun v => by
    rw [edgeDifferential_apply_wide, coeff_zero]
  have hu : ∀ {M : Type} [AddCommMonoid M] (f : km.Position → M), ∑ r, f r = f (.inl c0) := by
    intro M _ f
    refine Finset.sum_eq_single _ (fun r _ hr => absurd ?_ hr)
      fun h => absurd (Finset.mem_univ _) h
    rcases r with c | a | q
    · exact congrArg Sum.inl (Subsingleton.elim (α := Fin 1) _ _)
    · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) a)
    · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) q)
  have hsrc : ∀ {ε : ZMod 2} {i j : ℤ} {v : km.Chain 2}, km.HasTridegree 2 ε i j v →
      coeff 0 (v (kinkGen (true, .inl 1))) ≠ 0 → ε = 0 ∧ i = -1 ∧ j = 1 := by
    intro ε i j v hv hc
    obtain ⟨h1, h2, h3⟩ := hv _ 0 (MvPolynomial.mem_support_iff.2 hc)
    obtain ⟨p1, p2, p3⟩ := km.degrees_indexEquiv 2 (kinkGen (true, .inl 1))
    rw [hu] at p1 p2 p3
    exact ⟨h1.symm.trans p1, h2.symm.trans p2, h3.symm.trans (by
      change pieceDeg _ _ + 2 * ((0 : km.MarkVar →₀ ℕ).degree : ℤ) = 1
      rw [p3, map_zero]
      rfl)⟩
  obtain ⟨K, hK⟩ : ∃ K : km.Chain 2 →ₗ[ℚ] km.Chain 2, ∀ v, K v =
      coeff 0 (v (kinkGen (true, .inl 1))) •
        km.edgeDifferential 2 (Finsupp.single (kinkGen (true, .inr 0)) 1) :=
    ⟨((MvPolynomial.lcoeff ℚ 0).restrictScalars ℚ ∘ₗ
      (Finsupp.lapply (R := MvPolynomial km.MarkVar ℚ)
        (kinkGen (true, .inl 1))).restrictScalars ℚ).smulRight
      (km.edgeDifferential 2 (Finsupp.single (kinkGen (true, .inr 0)) 1)), fun v => rfl⟩
  refine ⟨LinkMarking.isChainMap_zero_iff.2 ⟨?_, fun v => ?_, K, ?_, fun v => ?_⟩, fun e => ?_⟩
  · intro ε i j v hv γ a ha
    rw [happ, factorDifferential_kinkGen_odd, Finsupp.smul_apply, Finsupp.single_apply] at ha
    by_cases hc : coeff 0 (v (kinkGen (true, .inl 1))) = 0
    · simp [hc] at ha
    obtain ⟨rfl, rfl, rfl⟩ := hsrc hv hc
    split_ifs at ha with hγ
    swap
    · simp at ha
    subst hγ
    rw [MvPolynomial.support_smul_eq hc] at ha
    have hd : (a.degree : ℕ) = 1 := by
      have := MvPolynomial.IsHomogeneous.coeff_eq_zero (d := a)
        (((MvPolynomial.isHomogeneous_C km.MarkVar (-3 : ℚ)).mul
          ((isHomogeneous_X ℚ markA).add (isHomogeneous_X ℚ markB))) : _)
      by_contra hne
      refine MvPolynomial.mem_support_iff.1 ha ?_
      simpa [map_ofNat] using this (by simpa using hne)
    obtain ⟨p1, p2, p3⟩ := km.degrees_indexEquiv 2 (kinkGen (true, .inl 1))
    rw [hu] at p1 p2 p3
    exact ⟨p1, p2, by
      change pieceDeg _ _ + 2 * (a.degree : ℤ) = _
      rw [p3, hd]
      rfl⟩
  · show km.factorDifferential 2 (kinkShift v) =
      paritySign 0 • kinkShift (km.factorDifferential 2 v)
    rw [happ, happ, constantCoeff_factorDifferential_wide, zero_smul, smul_zero,
      LinearMap.map_smul_of_tower, factorDifferential_kinkGen_odd, ← mul_one (-3 * _),
      ← smul_eq_mul, ← Finsupp.smul_single, map_smul, factorDifferential_kinkGen_wide,
      smul_zero, smul_zero]
  · intro ε i j v hv γ a ha
    rw [hK] at ha
    by_cases hc : coeff 0 (v (kinkGen (true, .inl 1))) = 0
    · simp [hc] at ha
    obtain ⟨rfl, rfl, rfl⟩ := hsrc hv hc
    rw [Finsupp.smul_apply, MvPolynomial.support_smul_eq hc, edgeDifferential_kinkGen_odd,
      Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply] at ha
    have key : ∀ x : Fin 2, kinkGen (false, .inr x) = γ → a = 0 →
        km.HasTridegree 2 (0 + (0 + 1)) (-1 + 1) (1 + (2 - ((2 : ℕ) + 1)))
          (Finsupp.single γ 1) := by
      rintro x rfl - δ b hb
      rw [Finsupp.single_apply] at hb
      split_ifs at hb with hδ
      swap
      · simp at hb
      subst hδ
      rw [MvPolynomial.support_one, Finset.mem_singleton] at hb
      subst hb
      obtain ⟨p1, p2, p3⟩ := km.degrees_indexEquiv 2 (kinkGen (false, .inr x))
      rw [hu] at p1 p2 p3
      refine ⟨p1, p2, ?_⟩
      change pieceDeg _ _ + 2 * ((0 : km.MarkVar →₀ ℕ).degree : ℤ) = _
      rw [p3, map_zero]
      fin_cases x <;> rfl
    have hne : kinkGen (false, .inr 1) ≠ kinkGen (false, .inr 0) := fun e =>
      absurd (congrFun e (.inl c0)) (show ((false, Sum.inr 1) : Bool × (Fin 2 ⊕ Fin 2)) ≠
        (false, Sum.inr 0) by decide)
    by_cases h0 : kinkGen (false, .inr 0) = γ
    · rw [if_pos h0, if_neg fun h1 => hne (h1.trans h0.symm), add_zero,
        MvPolynomial.support_one, Finset.mem_singleton] at ha
      exact key 0 h0 ha γ a (by simp [ha])
    · rw [if_neg h0, zero_add] at ha
      split_ifs at ha with h1
      · rw [MvPolynomial.support_one, Finset.mem_singleton] at ha
        exact key 1 h1 ha γ a (by simp [ha])
      · simp at ha
  · show km.edgeDifferential 2 (kinkShift v) - kinkShift (km.edgeDifferential 2 v) = _
    rw [happ, happ, he, zero_smul, sub_zero, LinearMap.map_smul_of_tower,
      differentials_commute_kinkGen_odd]
    rw [hK, hK, constantCoeff_factorDifferential_wide, zero_smul, smul_zero, add_zero,
      LinearMap.map_smul_of_tower]
  · exact edgeDifferential_comp_kinkShift_ne e

/-- Example. `ι` induces the map of homology of the birth: it takes the class `1` of the empty
diagram to the nonzero class of `X⁰` of the circle, in internal degree `1 - n`. -/
theorem exists_induces_birth (hn : 0 < n) :
    ∃ (f : totalHomology n (circles 0) →ₗ[ℚ] totalHomology n (circles 1))
      (z : homologyAt n (circles 0) 0 0)
      (w : homologyAt n (circles 1) 0 (0 + (1 - (n : ℤ)))),
      GradedModule.IsHomogeneous f (0, 1 - (n : ℤ)) ∧
      birthMatching.Induces n 1 0 (1 - (n : ℤ)) (unitMap n) f ∧
      Represents n (circles 1) 1 0 (0 + (1 - (n : ℤ)))
        (Finsupp.single (circleGen n ⟨0, hn⟩) 1) w ∧
      z ≠ 0 ∧ w ≠ 0 ∧ f (incl n _ 0 0 z) = incl n _ 0 (0 + (1 - (n : ℤ))) w := by
  obtain ⟨z, hz0, hz⟩ := represents_empty n
  obtain ⟨w, hw0, hw⟩ : ∃ w, w ≠ 0 ∧ Represents n (circles 1) 1 0 (0 + (1 - (n : ℤ)))
      (Finsupp.single (circleGen n ⟨0, hn⟩) 1) w := by
    rw [show 0 + (1 - (n : ℤ)) = 2 * (((⟨0, hn⟩ : Fin n) : ℕ) : ℤ) + 1 - n by simp]
    exact represents_circle n ⟨0, hn⟩
  obtain ⟨f, hfhom, hval, -⟩ := exists_homogeneous_eq n (circles 0) (circles 1) (d := (0 : ℤ))
    (e := 1 - (n : ℤ)) hz0 (zero_add 0) rfl w
  refine ⟨f, z, w, hfhom, DiscMatching.induces_zero_iff.2
    ⟨by simpa using (isInsideMap_unitMap n 1).isChainMap,
      fun ε i j v z' hv => ?_⟩, hw, hz0, hw0, hval⟩
  obtain ⟨-, -, -, hr⟩ := hv
  obtain ⟨r, hsrc, htgt⟩ := forget_unitMap n hn v
  change Represents n (circles 0) ε i j (emptyMarking.forget n v) z' at hr
  rw [hsrc] at hr
  rcases represents_empty_cases n hr with ⟨rfl, h⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨0, by simp, ?_⟩
    refine represents_zero_of_linkCoordinates n ?_
    change linkCoordinates n (circles 1) i (oneMark.forget n (unitMap n v)) = 0
    rw [htgt]
    rcases h with h | h
    · exact linkCoordinates_eq_zero n (isInDegree_circles n le_rfl _) (Ne.symm h)
    · rcases smul_eq_zero.1 h with h | h
      · rw [h, zero_smul, linkCoordinates_zero]
      · simp at h
  · refine ⟨r • w, ?_, ?_⟩
    · rw [hr.eq (hz.smul r), map_smul, map_smul, map_smul]
      exact congrArg (r • ·) hval
    · change Represents n (circles 1) (0 + 1) 0 _ (oneMark.forget n (unitMap n v)) (r • w)
      rw [htgt, zero_add (1 : ZMod 2)]
      exact hw.smul r

/-- Example. `ε` induces the map of homology of the death: it takes the class of `Xⁿ⁻¹` to the
class `1` of the empty diagram and the other powers to zero. -/
theorem exists_induces_death (hn : 0 < n) :
    ∃ (f : totalHomology n (circles 1) →ₗ[ℚ] totalHomology n (circles 0))
      (z : homologyAt n (circles 1) 0 (topDegree n))
      (w : homologyAt n (circles 0) 0 0),
      GradedModule.IsHomogeneous f (0, 1 - (n : ℤ)) ∧
      deathMatching.Induces n 1 0 (1 - (n : ℤ)) (traceMap n) f ∧
      Represents n (circles 1) 1 0 (topDegree n)
        (Finsupp.single (circleGen n ⟨n - 1, by omega⟩) 1) z ∧
      z ≠ 0 ∧ w ≠ 0 ∧ f (incl n _ _ _ z) = incl n _ 0 0 w := by
  obtain ⟨z, hz0, hz⟩ := represents_circle n ⟨n - 1, by omega⟩
  obtain ⟨w, hw0, hw⟩ := represents_empty n
  have hj : 2 * ((n - 1 : ℕ) : ℤ) + 1 - n + (1 - (n : ℤ)) = 0 := by omega
  obtain ⟨f, hfhom, hval, hoff⟩ := exists_homogeneous_eq n (circles 1) (circles 0) (d := (0 : ℤ))
    (e := 1 - (n : ℤ)) hz0 (zero_add 0) hj w
  refine ⟨f, z, w, hfhom, DiscMatching.induces_zero_iff.2
    ⟨by simpa using (isInsideMap_traceMap n hn 1).isChainMap,
      fun ε i j v z' hv => ?_⟩, hz, hz0, hw0, hval⟩
  obtain ⟨-, -, -, hr⟩ := hv
  have htgt := forget_traceMap n hn v
  change Represents n (circles 1) ε i j (oneMark.forget n v) z' at hr
  have zero_case : z' = 0 → linkCoordinates n (circles 0) i
      (emptyMarking.forget n (traceMap n v)) = 0 →
      ∃ z'' : homologyAt n (circles 0) i (j + (1 - (n : ℤ))),
        f (incl n (circles 1) i j z') = incl n (circles 0) i (j + (1 - (n : ℤ))) z'' ∧
        Represents n (circles 0) (ε + 1) i (j + (1 - (n : ℤ)))
          (emptyMarking.forget n (traceMap n v)) z'' := fun h0 hc =>
    ⟨0, by rw [h0, map_zero, map_zero, map_zero], represents_zero_of_linkCoordinates n hc⟩
  rcases represents_circle_cases n hr with ⟨hz', h⟩ | ⟨k, c, rfl, rfl, rfl, hv'⟩
  · refine zero_case hz' ?_
    rcases h with h | h
    · exact linkCoordinates_eq_zero n (isInDegree_circles n zero_le_one _) (Ne.symm h)
    · rw [htgt, h]
      simp [linkCoordinates_zero]
  · by_cases hk : k = ⟨n - 1, by omega⟩
    · subst hk
      rw [hv', Finsupp.smul_apply, Finsupp.single_eq_same] at htgt
      rw [hv'] at hr
      suffices H : ∀ j', j' = 0 → ∃ z'' : homologyAt n (circles 0) 0 j',
          f (incl n (circles 1) 0 _ z') = incl n (circles 0) 0 j' z'' ∧
            Represents n (circles 0) (1 + 1) 0 j' (emptyMarking.forget n (traceMap n v)) z'' from
        H _ hj
      rintro _ rfl
      refine ⟨c • w, ?_, ?_⟩
      · rw [hr.eq (hz.smul c), map_smul, map_smul, map_smul, hval]
      · rw [htgt, show (1 + 1 : ZMod 2) = 0 from rfl]
        simpa [smul_eq_C_mul] using hw.smul c
    · rw [hv', Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero, map_zero, zero_smul] at htgt
      · refine ⟨0, ?_, ?_⟩
        · rw [map_zero]
          exact hoff _ _ (fun e => hk (Fin.ext (by
            have := congrArg Prod.snd e; simp only at this ⊢; omega))) z'
        · change Represents n (circles 0) (1 + 1) 0 _ (emptyMarking.forget n (traceMap n v)) 0
          rw [htgt]
          exact represents_zero_of_linkCoordinates n (linkCoordinates_zero n _ 0)
      · intro e
        have := congrArg (fun γ : (minimalMarking (circles 1)).Index n =>
          (show Fin n from γ (.inr (.inr ⟨0, by decide +kernel⟩)))) e
        exact hk (by simpa [circleGen] using this.symm)

/-- Comparison. On the matching of a birth step two maps of the move differ by a nonzero factor
only, so there `IsMorseMap` is the unit of the source. -/
theorem isMorseMap_unique_birth {L : DiscMatching (circles 0) (circles 1)}
    {s : Knot.MovieStep (circles 0) (circles 1)} (hs : s.kind = .birth) (h : L.IsMadeBy s)
    {f g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} (hf : L.IsMorseMap n s.kind f)
    (hg : L.IsMorseMap n s.kind g) : ∃ c : ℚ, c ≠ 0 ∧ g = c • f := by
  obtain rfl := eq_birthMatching hs h
  rw [hs] at hf hg
  obtain ⟨a, ha, rfl⟩ := (isMorseMap_birth_iff n f).1 hf
  obtain ⟨b, hb, rfl⟩ := (isMorseMap_birth_iff n g).1 hg
  exact ⟨b / a, div_ne_zero (ne_zero_of_sign hb) (ne_zero_of_sign ha),
    by rw [smul_smul, div_mul_cancel₀ b (ne_zero_of_sign ha)]⟩

/-- Comparison. On the matching of a death step two maps of the move differ by a nonzero factor
only, so there `IsMorseMap` is the trace of the source. -/
theorem isMorseMap_unique_death (hn : 0 < n) {L : DiscMatching (circles 1) (circles 0)}
    {s : Knot.MovieStep (circles 1) (circles 0)} (hs : s.kind = .death) (h : L.IsMadeBy s)
    {f g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} (hf : L.IsMorseMap n s.kind f)
    (hg : L.IsMorseMap n s.kind g) : ∃ c : ℚ, c ≠ 0 ∧ g = c • f := by
  obtain rfl := eq_deathMatching hs h
  rw [hs] at hf hg
  obtain ⟨a, ha, rfl⟩ := (isMorseMap_death_iff n hn f).1 hf
  obtain ⟨b, hb, rfl⟩ := (isMorseMap_death_iff n hn g).1 hg
  exact ⟨b / a, div_ne_zero (ne_zero_of_trace n hb) (ne_zero_of_trace n ha),
    by rw [smul_smul, div_mul_cancel₀ b (ne_zero_of_trace n ha)]⟩

/-- Example. A flat disc presents every step of the birth of a circle on the empty diagram. -/
theorem isPresented_birth {s : Knot.MovieStep (circles 0) (circles 1)} (hs : s.kind = .birth) :
    IsPresented s := by
  obtain ⟨F, G, E, s', -, -, hk, -, -, h⟩ := Knot.exists_isBirthStep (circles 0).2 (circles 1).2
  obtain rfl := step_eq (X := circles 0) (Y := circles 1) s s' (hs.trans hk.symm) fun j => j.elim0
  exact ⟨F, G, E, h⟩

/-- Example. The disc upside down presents every step of the death of a circle. -/
theorem isPresented_death {s : Knot.MovieStep (circles 1) (circles 0)} (hs : s.kind = .death) :
    IsPresented s := by
  obtain ⟨F, G, E, s', -, -, hk, -, -, h⟩ := Knot.exists_isDeathStep (circles 1).2 (circles 0).2
  obtain rfl := step_eq (X := circles 1) (Y := circles 0) s s' (hs.trans hk.symm)
    fun _ j' => j'.elim0
  exact ⟨F, G, E, h⟩

/-- Example. The product presents every step of an isotopy of the empty diagram. -/
theorem isPresented_isotopy_empty {s : Knot.MovieStep (circles 0) (circles 0)}
    (hs : s.kind = .isotopy) : IsPresented s := by
  obtain ⟨F, -⟩ := Knot.exists_isBirthStep (circles 0).2 (circles 1).2
  obtain rfl := step_eq (X := circles 0) (Y := circles 0) s
    (Knot.MoveKind.isotopy, Eq, Eq, fun _ _ => False, fun _ _ => False) hs fun j => j.elim0
  exact ⟨F, F, _, Knot.represents_isotopy_cylinder F⟩

/-- Example. The birth of a circle on the empty diagram has a map, nonzero of degree
`(0, 1 - n)`, and only that one up to a factor. -/
theorem isStepMap_birth (hn : 0 < n) {s : Knot.MovieStep (circles 0) (circles 1)}
    (hs : s.kind = .birth) :
    ∃ (f : GradedMap n (circles 0) (circles 1))
      (z : homologyAt n (circles 0) 0 0)
      (w : homologyAt n (circles 1) 0 (0 + (1 - (n : ℤ)))),
      Represents n (circles 1) 1 0 (0 + (1 - (n : ℤ)))
          (Finsupp.single (circleGen n ⟨0, hn⟩) 1) w ∧
        z ≠ 0 ∧ w ≠ 0 ∧ f.1 (incl n _ 0 0 z) = incl n _ 0 (0 + (1 - (n : ℤ))) w ∧
        IsStepMap n s (classOf f) ∧ ∀ ψ, IsStepMap n s ψ → ψ = classOf f := by
  obtain ⟨f, z, w, hhom, hind, hw, hz0, hw0, hval⟩ := exists_induces_birth n hn
  refine ⟨⟨f, _, hhom⟩, z, w, hw, hz0, hw0, hval, ?_, fun ψ hψ => ?_⟩
  · refine ⟨isPresented_birth hs, birthMatching, isMadeBy_birth_death.1 s hs,
      ⟨unitMap n, ⟨f, _, hhom⟩, ?_, rfl, ?_, ?_⟩, fun L' hL' _ g f' hg hi => ?_⟩
    · rw [hs]; exact (isMorseMap_birth_iff n _).2 ⟨1, .inl rfl, (one_smul _ _).symm⟩
    · simpa [hs, stepEulerCharacteristic] using hhom
    · simpa [hs, stepEulerCharacteristic, stepParity] using hind
    · obtain rfl := eq_birthMatching hs hL'
      rw [hs] at hg hi
      obtain ⟨c, hc, rfl⟩ := (isMorseMap_birth_iff n _).1 hg
      simp only [stepEulerCharacteristic, stepParity, mul_one] at hi
      exact (class_smul n _ f' (ne_zero_of_sign hc)
        ((induces_smul_iff n (fun l => l.elim0) hind c f'.1).1 hi)).symm
  · obtain ⟨-, L, hL, ⟨g, f', hg, rfl, -, hind'⟩, -⟩ := hψ
    obtain rfl := eq_birthMatching hs hL
    rw [hs] at hind' hg
    obtain ⟨c, hc, rfl⟩ := (isMorseMap_birth_iff n g).1 hg
    simp only [stepEulerCharacteristic, stepParity, mul_one] at hind'
    exact class_smul n _ f' (ne_zero_of_sign hc)
      ((induces_smul_iff n (fun l => l.elim0) hind c f'.1).1 hind')

/-- Example. The death of a circle has a map, nonzero of degree `(0, 1 - n)`, and only that one
up to a factor. -/
theorem isStepMap_death (hn : 0 < n) {s : Knot.MovieStep (circles 1) (circles 0)}
    (hs : s.kind = .death) :
    ∃ (f : GradedMap n (circles 1) (circles 0))
      (z : homologyAt n (circles 1) 0 (topDegree n))
      (w : homologyAt n (circles 0) 0 0),
      Represents n (circles 1) 1 0 (topDegree n)
        (Finsupp.single (circleGen n ⟨n - 1, by omega⟩) 1) z ∧
      z ≠ 0 ∧ w ≠ 0 ∧ f.1 (incl n _ _ _ z) = incl n _ 0 0 w ∧
        IsStepMap n s (classOf f) ∧ ∀ ψ, IsStepMap n s ψ → ψ = classOf f := by
  obtain ⟨f₁, z, w₁, hhom₁, hind₁, hz, hz0, hw₁, hval₁⟩ := exists_induces_death n hn
  have hζ : ((n : ℚ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  obtain ⟨f, w, hhom, hind, hw0, hval⟩ : ∃ f w, GradedModule.IsHomogeneous f _ ∧
      deathMatching.Induces n 1 0 _ (((n : ℚ) + 1)⁻¹ • traceMap n) f ∧ w ≠ 0 ∧
        f (incl n _ _ _ z) = incl n _ 0 0 w :=
    ⟨((n : ℚ) + 1)⁻¹ • f₁, ((n : ℚ) + 1)⁻¹ • w₁,
      fun a x => by
        obtain ⟨y, hy⟩ := hhom₁ a x
        exact ⟨((n : ℚ) + 1)⁻¹ • y, by rw [LinearMap.smul_apply, hy, map_smul]⟩,
      hind₁.smul _ (isChainMap_smul n hind₁.1 _), smul_ne_zero hζ hw₁,
      by rw [LinearMap.smul_apply, hval₁, map_smul]⟩
  refine ⟨⟨f, _, hhom⟩, z, w, hz, hz0, hw0, hval, ?_, fun ψ hψ => ?_⟩
  · refine ⟨isPresented_death hs, deathMatching, isMadeBy_birth_death.2 s hs,
      ⟨((n : ℚ) + 1)⁻¹ • traceMap n, ⟨f, _, hhom⟩, ?_, rfl, ?_, ?_⟩, fun L' hL' _ g f' hg hi => ?_⟩
    · rw [hs]; exact (isMorseMap_death_iff n hn _).2
        ⟨_, .inl (inv_mul_cancel₀ (by positivity)), rfl⟩
    · simpa [hs, stepEulerCharacteristic] using hhom
    · simpa [hs, stepEulerCharacteristic, stepParity] using hind
    · obtain rfl := eq_deathMatching hs hL'
      rw [hs] at hg hi
      obtain ⟨c, hc, rfl⟩ := (isMorseMap_death_iff n hn _).1 hg
      rw [← div_mul_cancel₀ c hζ, ← smul_smul] at hi
      simp only [stepEulerCharacteristic, stepParity, mul_one] at hi
      exact (class_smul n _ f' (div_ne_zero (ne_zero_of_trace n hc) hζ)
        ((induces_smul_iff n (fun _ => one_pos) hind _ f'.1).1 hi)).symm
  · obtain ⟨-, L, hL, ⟨g, f', hg, rfl, -, hind'⟩, -⟩ := hψ
    obtain rfl := eq_deathMatching hs hL
    rw [hs] at hind' hg
    obtain ⟨c, hc, rfl⟩ := (isMorseMap_death_iff n hn g).1 hg
    rw [← div_mul_cancel₀ c hζ, ← smul_smul] at hind'
    simp only [stepEulerCharacteristic, stepParity, mul_one] at hind'
    exact class_smul n _ f' (div_ne_zero (ne_zero_of_trace n hc) hζ)
        ((induces_smul_iff n (fun _ => one_pos) hind _ f'.1).1 hind')

/-- Non-example. The zero map is no map of a birth. -/
theorem not_isStepMap_birth_zero (hn : 0 < n) {s : Knot.MovieStep (circles 0) (circles 1)}
    (hs : s.kind = .birth) (f : GradedMap n (circles 0) (circles 1)) (hf : f.1 = 0) :
    ¬ IsStepMap n s (classOf f) := by
  intro h
  obtain ⟨f₀, z, w, -, -, hw, hval, -, huniq⟩ := isStepMap_birth n hn hs
  have := class_eq_zero n (huniq _ h).symm hf
  rw [this, LinearMap.zero_apply] at hval
  exact hw (incl_injective n _ _ _ (hval.symm.trans (map_zero _).symm))

/-- Non-example. No circle can be born from the empty diagram to the empty diagram. -/
theorem not_isStepMap_falseBirth (φ : homologyObject n (circles 0) ⟶ homologyObject n (circles 0)) :
    ¬ IsStepMap n falseBirth φ := by
  rintro ⟨-, ⟨m, m', P, M⟩, ⟨-, -, -, -, -, -, -, hshape⟩, -⟩
  obtain rfl := eq_emptyMarking m'
  have h := hshape.2.2.2
  rw [Nat.card_of_isEmpty] at h
  exact zero_ne_one h

/-- Property. The map of a movie has the degree `(0, (1 - n) χ)`, `χ` the sum over the steps. -/
theorem isMovieMap_hasDegree {X : Σ P : Diagram.PD, P.Orientation} :
    ∀ {Z : Σ P : Diagram.PD, P.Orientation} (m : Knot.Movie X Z)
      (φ : homologyObject n X ⟶ homologyObject n Z), IsMovieMap n m φ →
      GradedModule.ProjCat.HasDegree φ ((0 : ℤ), (1 - (n : ℤ)) * movieEuler m)
  | _, @Quiver.Path.nil _ Knot.movieQuiver _, φ, h => by
    have h' : GradedModule.IsHomogeneous
        (LinearMap.id : totalHomology n X →ₗ[ℚ] totalHomology n X) (0, 0) := fun i x => by
      rw [Prod.mk_zero_zero, add_zero]; exact ⟨x, rfl⟩
    refine ⟨⟨LinearMap.id, _, h'⟩, ?_, h⟩
    simpa [movieEuler] using h'
  | _, @Quiver.Path.cons _ Knot.movieQuiver _ _ _ m s, φ, h => by
    obtain ⟨ψ, χ, hψ, ⟨-, L, -, ⟨g, f, -, hχ, hf, -⟩, -⟩, rfl⟩ := h
    have := hasDegree_comp n (isMovieMap_hasDegree m ψ hψ) (⟨f, hf, hχ⟩ :
      GradedModule.ProjCat.HasDegree χ (0, (1 - (n : ℤ)) * stepEulerCharacteristic s.kind))
    simpa [movieEuler, mul_add] using this

/-- Property. The movie without steps has exactly the identity; a single step exactly its maps. -/
theorem isMovieMap_single {X Y : Σ P : Diagram.PD, P.Orientation} (s : Knot.MovieStep X Y)
    (φ : homologyObject n X ⟶ homologyObject n Y) (ψ : homologyObject n X ⟶ homologyObject n X) :
    (IsMovieMap n (Knot.Movie.nil X) ψ ↔ ψ = 𝟙 _) ∧
      (IsMovieMap n ((Knot.Movie.nil X).snoc s) φ ↔ IsStepMap n s φ) := by
  refine ⟨Iff.rfl, ⟨?_, fun h => ⟨𝟙 _, φ, rfl, h, (Category.id_comp φ).symm⟩⟩⟩
  rintro ⟨_, χ, rfl, hχ, rfl⟩
  rwa [Category.id_comp]

/-- Property. Movies one after the other have composites of their maps, in that order. -/
theorem isMovieMap_comp {X Y : Σ P : Diagram.PD, P.Orientation} (m : Knot.Movie X Y)
    {φ : homologyObject n X ⟶ homologyObject n Y} (hφ : IsMovieMap n m φ) :
    ∀ {Z : Σ P : Diagram.PD, P.Orientation} (m' : Knot.Movie Y Z)
      (ψ : homologyObject n Y ⟶ homologyObject n Z), IsMovieMap n m' ψ →
      IsMovieMap n (@Quiver.Path.comp _ Knot.movieQuiver _ _ _ m m') (φ ≫ ψ)
  | _, @Quiver.Path.nil _ Knot.movieQuiver _, ψ, h => by
    obtain rfl : ψ = 𝟙 _ := h
    rw [Category.comp_id]
    exact hφ
  | _, @Quiver.Path.cons _ Knot.movieQuiver _ _ _ m' s, ψ, h => by
    obtain ⟨ψ', χ, hψ', hχ, rfl⟩ := h
    exact ⟨φ ≫ ψ', χ, isMovieMap_comp m hφ m' ψ' hψ', hχ, (Category.assoc _ _ _).symm⟩

/-- Non-example. A movie with an impossible step has no map. -/
theorem not_isMovieMap_falseBirth
    (φ : homologyObject n (circles 0) ⟶ homologyObject n (circles 0)) :
    ¬ IsMovieMap n ((Knot.Movie.nil (circles 0)).snoc falseBirth) φ := fun h =>
  not_isStepMap_falseBirth n φ ((isMovieMap_single n falseBirth φ (𝟙 _)).2.1 h)

/-- Value. The map of the movie without steps on the empty diagram does not vanish: it keeps the
nonzero class of `1`. -/
theorem isMovieMap_nil_empty_ne_zero {f : GradedMap n (circles 0) (circles 0)}
    (h : IsMovieMap n (Knot.Movie.nil (circles 0)) (classOf f)) : f.1 ≠ 0 := by
  intro h0
  obtain ⟨z, hz, -⟩ := represents_empty n
  have h1 : (LinearMap.id : totalHomology n (circles 0) →ₗ[ℚ] totalHomology n (circles 0)) = 0 :=
    class_eq_zero n (g := ⟨LinearMap.id, 0, fun i x => by rw [add_zero]; exact ⟨x, rfl⟩⟩)
      h.symm h0
  exact hz (incl_injective n _ _ _ ((LinearMap.congr_fun h1 _).trans (map_zero _).symm))

/-- Example. The sphere, born and died, has a movie, and for `n ≥ 2` whatever is `C(S)` is zero,
so the identity is not. -/
theorem isCobordismMap_sphere (hn : 1 < n) :
    ∃ (F : Knot.Frame (circles 0)) (S : Knot.LinkCobordism F.link F.link),
      (∃ (z : Knot.Movie (circles 0) (circles 0))
        (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)), z.Represents F J F S) ∧
      (∀ φ, IsCobordismMap n F F S φ →
        ∃ f : GradedMap n (circles 0) (circles 0), f.1 = 0 ∧ φ = classOf f) ∧
      ¬ IsCobordismMap n F F S (𝟙 _) := by
  obtain ⟨F, G, E, E', b, d, hb, hd, -, -, hrep⟩ :=
    Knot.exists_represents_birth_death (circles 0).2 (circles 1).2
  have key : ∀ φ, IsCobordismMap n F F (E.stack E') φ →
      ∃ f : GradedMap n (circles 0) (circles 0), f.1 = 0 ∧ φ = classOf f := by
    intro φ hφ
    obtain ⟨f, hf, rfl⟩ := isMovieMap_hasDegree n _ φ (hφ.2 _ _ hrep)
    refine ⟨f, eq_zero_of_hasDegree_empty n (d := (1 - (n : ℤ)) * 2) ?_ ?_, rfl⟩
    · omega
    · simp [movieEuler, hb, hd, stepEulerCharacteristic] at hf
      exact hf
  refine ⟨F, E.stack E', ⟨_, _, hrep⟩, key, fun h => ?_⟩
  obtain ⟨f, hf, he⟩ := key _ h
  have h1 : (LinearMap.id : totalHomology n (circles 0) →ₗ[ℚ] totalHomology n (circles 0)) = 0 :=
    class_eq_zero n (g := ⟨LinearMap.id, 0, fun i x => by rw [add_zero]; exact ⟨x, rfl⟩⟩) he hf
  obtain ⟨z, hz, -⟩ := represents_empty n
  exact hz (incl_injective n _ _ _ ((LinearMap.congr_fun h1 _).trans (map_zero _).symm))

/-- Property. `C(S)` is a map of every movie that presents `S`, and depends only on `S` up to
isotopy. -/
theorem isCobordismMap_isotopic {X Y : Σ P : Diagram.PD, P.Orientation} {F₀ : Knot.Frame X}
    {F₁ : Knot.Frame Y} {S S' : Knot.LinkCobordism F₀.link F₁.link} (h : S.IsotopicB S')
    {φ : homologyObject n X ⟶ homologyObject n Y} (hφ : IsCobordismMap n F₀ F₁ S φ) :
    IsCobordismMap n F₀ F₁ S' φ :=
  ⟨hφ.1.elim fun z hz => hz.elim fun J hJ => ⟨z, J, hJ.of_isotopic h.symm⟩,
    fun z J hz => hφ.2 z J (hz.of_isotopic h)⟩

/-- Property. A cobordism with a map `C(S)` is presented by a movie that has this map: no morphism
meets the condition by lack of movies. -/
theorem isCobordismMap_exists_movie {X Y : Σ P : Diagram.PD, P.Orientation} {F₀ : Knot.Frame X}
    {F₁ : Knot.Frame Y} {S : Knot.LinkCobordism F₀.link F₁.link}
    {φ : homologyObject n X ⟶ homologyObject n Y} (hφ : IsCobordismMap n F₀ F₁ S φ) :
    ∃ (z : Knot.Movie X Y) (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      z.Represents F₀ J F₁ S ∧ IsMovieMap n z φ :=
  hφ.1.elim fun z hz => hz.elim fun J hJ => ⟨z, J, hJ, hφ.2 z J hJ⟩

/-- Property. If a movie that presents `S` has one map only, so has `S`. -/
theorem isCobordismMap_unique {X Y : Σ P : Diagram.PD, P.Orientation} {F₀ : Knot.Frame X}
    {F₁ : Knot.Frame Y} {S : Knot.LinkCobordism F₀.link F₁.link} {z : Knot.Movie X Y}
    {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)}
    (hz : z.Represents F₀ J F₁ S) (huniq : ∀ φ ψ, IsMovieMap n z φ → IsMovieMap n z ψ → φ = ψ)
    {φ ψ : homologyObject n X ⟶ homologyObject n Y} (hφ : IsCobordismMap n F₀ F₁ S φ)
    (hψ : IsCobordismMap n F₀ F₁ S ψ) : φ = ψ :=
  huniq φ ψ (hφ.2 z J hz) (hψ.2 z J hz)

/-- Value. Erasing no mark on a markless circle keeps each `Xᵏ`. -/
theorem forget_markless (k : Fin n) :
    (minimalMarking (circles 1)).forget n (Finsupp.single (circleGen n k) 1) =
      Finsupp.single (circleGen n k) 1 :=
  forget_circleGen n k

/-- Example. A circle may be without a mark: its basis element is kept, and the identity induces
the identity. -/
theorem induces_id_markless :
    (identityMatching (minimalMarking (circles 1))).Induces n 0 0 0 LinearMap.id LinearMap.id := by
  refine DiscMatching.induces_zero_iff.2 ⟨isChainMap_id n _, fun ε i j v z hv => ?_⟩
  rw [add_zero j, add_zero ε]
  exact ⟨z, rfl, hv.2.2.2⟩

/-- Value. On that circle the identity induces nothing else. -/
theorem eq_id_of_induces_markless {f : totalHomology n (circles 1) →ₗ[ℚ] totalHomology
    n (circles 1)}
    (hf : (identityMatching (minimalMarking (circles 1))).Induces n 0 0 0 LinearMap.id f) :
    f = LinearMap.id := by
  refine DirectSum.linearMap_ext ℚ fun ⟨i, j⟩ => LinearMap.ext_on
    (span_eq_top_of_lift n (identityMatching (minimalMarking (circles 1)))
      (fun ε i j v hv => ⟨v, hv, lift_markless n hv⟩) i j) ?_
  rintro z ⟨ε, v, hv⟩
  obtain ⟨z₁, e₁, r₁⟩ := (DiscMatching.induces_zero_iff.1 hf).2 ε i j v z hv
  obtain ⟨z₂, e₂, r₂⟩ := (DiscMatching.induces_zero_iff.1 (induces_id_markless n)).2 ε i j v z hv
  rw [LinearMap.comp_apply, LinearMap.comp_apply, e₁, e₂, r₁.eq r₂]

/-- Value. With nothing inside, the identity of the empty diagram induces exactly the identity
on homology, not its negative. -/
theorem induces_id_empty :
    (identityMatching emptyMarking).Induces n 0 0 0 LinearMap.id LinearMap.id := by
  refine DiscMatching.induces_zero_iff.2 ⟨isChainMap_id n _, fun ε i j v z hv => ?_⟩
  rw [add_zero j, add_zero ε]
  exact ⟨z, rfl, hv.2.2.2⟩

/-- Example. The saddle step is a step of a movie: the saddle of `Knot.exists_isRealizedBy_saddle`
presents it, none of the two ovals at its top being the ellipse at its bottom. -/
theorem isPresented_saddle : IsPresented saddleStep := by
  obtain ⟨F, G, E, s, hF, -, hFc, hGc, hk, hs, -, -, -, h⟩ :=
    Knot.exists_isRealizedBy_saddle (circles 1).2 (circles 2).2
  have hst : Knot.IsSaddleStep F G E s := by simpa [Knot.MovieStep.IsRealizedBy, hk] using hs
  obtain ⟨e, h0, τ, γ, -, -, -, -, -, -, -, hloop, -⟩ := hst
  obtain rfl := step_eq (X := circles 1) (Y := circles 2) s saddleStep hk fun j j' =>
    iff_of_false (fun hj => by
      have hp : (!₂[(1 / 2 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ F.link.carrier :=
        (hFc _).2 ⟨by simp, by norm_num⟩
      obtain ⟨i, θ, hθ⟩ : ∃ i θ, F.link i θ =
        (!₂[(1 / 2 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
        simpa [Knot.Link.carrier] using hp
      have hmem : F.diagram (F.loop j) θ ∈ Set.range (G.diagram (G.loop j')) :=
        ((hloop j j').1 hj) ▸ Set.mem_range_self θ
      obtain rfl : i = (F.loop j : Fin F.n) := Fin.ext (by omega)
      obtain ⟨θ', hθ'⟩ := hmem
      rw [F.isProjectionOf.1, G.isProjectionOf.1, hθ] at hθ'
      obtain ⟨h2, h0'⟩ := (hGc _).1 (Set.mem_iUnion.2 ⟨_, Set.mem_range_self θ'⟩)
      have e0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hθ'
      have e1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hθ'
      simp [Diagram.vertProj] at e0 e1
      rw [e0, e1, Knot.saddleProfile_of_ge _ (by norm_num),
        Knot.saddleBump_of_sq_le (by norm_num)] at h0'
      norm_num at h0') id
  exact ⟨F, G, E, h⟩

/-- Example. The matching of the saddle from one circle to two is that of the saddle step: two
arcs inside on both sides, all four marks on the boundary of the disc. -/
theorem isMadeBy_saddle : saddleMatching.IsMadeBy saddleStep := by
  have hends : ∀ i : Fin 4, fourMarks.ends (srcPos i) = [src i, src (i + 1)] ∧
      twoCircles.ends (tgtPos i) = [tgt i, tgt (![1, 0, 3, 2] i)] := fun i => by
    fin_cases i <;> exact ⟨rfl, rfl⟩
  have hsi : Function.Injective src := fun i j h => by
    exact Fin.ext (congrArg (fun p : Σ _ : Fin 1, Fin 4 => (p.2 : ℕ))
      (Sum.inr_injective (Sum.inr_injective h)))
  have hinside : ∀ i : Fin 4, (if i = 0 ∨ i = 2 then some (tgtPos i) else none) = none →
      i = 1 ∨ i = 3 := fun i h => by fin_cases i <;> simp at h ⊢
  have hinside' : ∀ i : Fin 4, (if i = 0 ∨ i = 2 then some (srcPos i) else none) = none →
      i = 1 ∨ i = 3 := fun i h => by fin_cases i <;> simp at h ⊢
  refine ⟨fun _ => Nat.succ_pos _, fun _ => Nat.succ_pos _, fun u u' hu => ?_, ?_, ?_,
    fun x x' hx => ?_, fun d => d.1.elim0, ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := srcPos_surjective u
    replace hu : saddlePositions (srcPos i) = some u' := hu
    rw [mem_saddlePositions] at hu
    split_ifs at hu with hi
    obtain rfl := Option.some.inj hu
    refine ⟨rfl, ?_, fun c => c.elim0⟩
    change List.Forall₂ _ (fourMarks.ends (srcPos i)) (twoCircles.ends (tgtPos i))
    rw [(hends i).1, (hends i).2]
    rcases hi with rfl | rfl <;> exact .cons rfl (.cons rfl .nil)
  · intro x _ u v hu hv a b ha hb
    obtain ⟨i, rfl⟩ := srcPos_surjective u
    obtain ⟨j, rfl⟩ := srcPos_surjective v
    replace hu : saddlePositions (srcPos i) = none := hu
    replace hv : saddlePositions (srcPos j) = none := hv
    rw [mem_saddlePositions] at hu hv
    change (fourMarks.ends (srcPos i))[a]? = some x at ha
    change (fourMarks.ends (srcPos j))[b]? = some x at hb
    rw [(hends _).1] at ha hb
    rcases hinside _ hu with rfl | rfl <;> rcases hinside _ hv with rfl | rfl <;>
      rcases a with _ | _ | a <;> simp at ha <;> subst ha <;>
      rcases b with _ | _ | b <;> simp [hsi.eq_iff] at hb ⊢
  · intro x _ u v hu hv a b ha hb
    obtain ⟨i, rfl⟩ := tgtPos_surjective u
    obtain ⟨j, rfl⟩ := tgtPos_surjective v
    replace hu : saddlePositions.symm (tgtPos i) = none := hu
    replace hv : saddlePositions.symm (tgtPos j) = none := hv
    rw [mem_saddlePositions_symm] at hu hv
    change (twoCircles.ends (tgtPos i))[a]? = some x at ha
    change (twoCircles.ends (tgtPos j))[b]? = some x at hb
    rw [(hends _).2] at ha hb
    rcases hinside' _ hu with rfl | rfl <;> rcases hinside' _ hv with rfl | rfl <;>
      rcases a with _ | _ | a <;> simp at ha <;>
      obtain rfl := Option.some.inj ha <;>
      rcases b with _ | _ | b <;> simp at hb ⊢ <;>
      first | rfl | exact absurd (tgt_injective (Option.some.inj hb)) (by decide)
  · obtain rfl : saddleMarks x = x' := Option.some.inj hx
    obtain ⟨i, rfl⟩ := mark_cases x
    exact Or.inr ⟨rfl, fun k => id, fun k => id⟩
  · refine ⟨Nat.card_eq_zero.2 (Or.inl ⟨fun x => x.1.elim0⟩), ?_,
      Nat.card_eq_zero.2 (Or.inl ⟨fun x => Option.some_ne_none _ x.2⟩)⟩
    refine (Nat.card_congr (Equiv.subtypeEquiv (p := fun i : Fin 4 => i ≠ 0 ∧ i ≠ 2)
      (finCongr (show 4 = fourMarks.linkArcs.length by decide +kernel)) fun i => ?_)).symm.trans ?_
    · exact (show _ ↔ _ from by simp).trans
        (iff_of_eq (congrArg (· = none) (mem_saddlePositions i))).symm
    · rw [Nat.card_eq_fintype_card]; decide
  · refine ⟨Nat.card_eq_zero.2 (Or.inl ⟨fun x => x.1.elim0⟩), ?_,
      Nat.card_eq_zero.2 (Or.inl ⟨fun x => Option.some_ne_none _ x.2⟩)⟩
    refine (Nat.card_congr (Equiv.subtypeEquiv (p := fun i : Fin 4 => i ≠ 0 ∧ i ≠ 2)
      (finCongr (show 4 = twoCircles.linkArcs.length by decide +kernel)) fun i => ?_)).symm.trans ?_
    · exact (show _ ↔ _ from by simp).trans
        (iff_of_eq (congrArg (· = none) (mem_saddlePositions_symm i))).symm
    · rw [Nat.card_eq_fintype_card]; decide

/-- Example. `η` tensored with the identity of two arcs is a map of a saddle from one circle to
two, for every admissible `r`. -/
theorem isMorseMap_saddle_of {r : MvPolynomial (Fin 4) ℚ} (hr : HasDegree r (2 * (n : ℤ) - 4)) :
    saddleMatching.IsMorseMap n .saddle (saddleChainMap n r) := by
  have v3 : Function.update (fun _ : Fin 4 => (0 : Fin 2)) 3 1 = ![0, 0, 0, 1] := by decide
  have v1 : Function.update (fun _ : Fin 4 => (0 : Fin 2)) 1 1 = ![0, 1, 0, 0] := by decide
  have v31 : Function.update ![0, 0, 0, 1] 1 (1 : Fin 2) = (![0, 1, 0, 1] : Fin 4 → Fin 2) := by
    decide
  have v13 : Function.update ![0, 1, 0, 0] 3 (1 : Fin 2) = (![0, 1, 0, 1] : Fin 4 → Fin 2) := by
    decide
  have hs : ∀ i : Fin 4, i ≠ 0 → i ≠ 2 → saddlePositions (srcPos i) = none := fun i h0 h2 => by
    rw [mem_saddlePositions, if_neg (by tauto)]
  have ht : ∀ i : Fin 4, i ≠ 0 → i ≠ 2 → saddlePositions.symm (tgtPos i) = none :=
    fun i h0 h2 => by rw [mem_saddlePositions_symm, if_neg (by tauto)]
  obtain ⟨hout, hshape⟩ := matchesOutside_of_isMadeBy isMadeBy_saddle
  refine ⟨hout, hshape, ?_, r, hr, isOutsideLinear_saddleChainMap n,
    ⟨3, by decide +kernel⟩, ⟨1, by decide +kernel⟩, ⟨1, by decide +kernel⟩,
    ⟨3, by decide +kernel⟩, src, tgt, 1, Or.inl rfl, by decide, by decide,
    hs 3 (by decide) (by decide), hs 1 (by decide) (by decide),
    ht 1 (by decide) (by decide), ht 3 (by decide) (by decide),
    fun i => rfl, rfl, rfl, rfl, rfl, fun γ γ' hγ hγ' => ?_⟩
  · simpa [stepEulerCharacteristic] using (isInsideMap_saddleChainMap n hr).isChainMap
  obtain rfl := base_eq_srcGen n hγ
  obtain rfl := base_eq_tgtGen n hγ'
  dsimp only
  rw [srcUp n _ 3 rfl _ ⟨3, by decide +kernel⟩ rfl, map_zsmul (fourMarks.arcUp n ⟨1, _⟩), v3,
    srcUp n _ 1 rfl _ ⟨1, by decide +kernel⟩ rfl, srcUp n _ 1 rfl _ ⟨1, by decide +kernel⟩
      rfl, v1, v31,
    tgtUp n _ 1 rfl _ ⟨1, by decide +kernel⟩ rfl, tgtUp n _ 3 rfl _ ⟨3, by decide +kernel⟩ rfl, v1,
      v3,
    map_zsmul (twoCircles.arcUp n ⟨3, _⟩), tgtUp n _ 3 rfl _ ⟨3, by decide +kernel⟩ rfl, v13]
  simp [before, Fin.sum_univ_four, paritySign, Finsupp.smul_single]
  rw [show (fun _ : Fin 4 => (0 : Fin 2)) = ![0, 0, 0, 0] by decide]
  exact saddleChainMap_inner n (r := r)

/-- Example. So is `η` at `r = 0`. -/
theorem isMorseMap_saddle : saddleMatching.IsMorseMap n .saddle (saddleChainMap n 0) :=
  isMorseMap_saddle_of n (HasDegree.zero _)

/-- The marks of the two circles as variables. -/
abbrev tgtVar (i : Fin 4) : MvPolynomial twoCircles.MarkVar ℚ :=
  X (tgt i)

/-- Value. Whatever labelling is used, for `n = 2` a saddle map takes `1` to plus or minus the
odd generator of each new arc times the sum of its two marks and half that of the other two, with
opposite signs, up to the number `r` times a difference of marks. -/
theorem saddle_base_two {f : fourMarks.Chain 2 →ₗ[ℚ] twoCircles.Chain 2}
    (hf : saddleMatching.IsMorseMap 2 .saddle f) :
    ∃ c a : ℚ, (c = 1 ∨ c = -1) ∧ f (Finsupp.single (srcGen 2 fun _ => 0) 1) =
      c • (Finsupp.single (tgtGen 2 ![0, 1, 0, 0])
          (tgtVar 0 + tgtVar 1 + C 2⁻¹ * (tgtVar 2 + tgtVar 3) + (tgtVar 3 - tgtVar 2) * C a) -
        Finsupp.single (tgtGen 2 ![0, 0, 0, 1])
          (tgtVar 2 + tgtVar 3 + C 2⁻¹ * (tgtVar 0 + tgtVar 1) + (tgtVar 1 - tgtVar 0) * C a)) := by
  simp only [tgtVar]
  obtain ⟨-, -, -, r, hr, -, j₁, j₂, j₁', j₂', x, x', c, hc, hj, hj', h₁, h₂, h₁', h₂', -, -, -, g₁,
    g₂, hval⟩ := hf
  obtain ⟨hv, -, -, -⟩ := hval (srcGen 2 fun _ => 0) (tgtGen 2 fun _ => 0)
    ⟨fun i => i.elim0, fun _ => rfl⟩ ⟨fun i => i.elim0, fun _ => rfl⟩
  have hne : (j₁' : ℕ) ≠ j₂' := fun h => hj' (Fin.ext h)
  have hC : (C 2⁻¹ : MvPolynomial twoCircles.MarkVar ℚ) + C 2⁻¹ = 1 := by
    rw [← map_add]; norm_num
  have hget : ∀ (j : Fin twoCircles.linkArcs.length) (i : Fin 4), (j : ℕ) = i →
      twoCircles.linkArcs.get j = (tgt i, tgt (![1, 0, 3, 2] i)) := fun j i h => by
    rw [← (linkArcs_get_pos i).2]; exact congrArg _ (Fin.ext h)
  have hv1 : Function.update (fun _ : Fin 4 => (0 : Fin 2)) 1 1 = ![0, 1, 0, 0] := by decide
  have hv3 : Function.update (fun _ : Fin 4 => (0 : Fin 2)) 3 1 = ![0, 0, 0, 1] := by decide
  obtain ⟨a, rfl⟩ := exists_eq_C_of_hasDegree_zero r (HasDegree.congr hr (by norm_num))
  have hη : ∀ y₀ y₁ y₂ y₃ : Fin 4, x' 0 = tgt y₀ → x' 1 = tgt y₁ → x' 2 = tgt y₂ → x' 3 = tgt y₃ →
      rename x' ((saddleMatrices 2 (C a)).1 0 0) =
          (X (tgt y₀) + X (tgt y₁) + C 2⁻¹ * (X (tgt y₂) + X (tgt y₃)) +
            (X (tgt y₃) - X (tgt y₂)) * C a :
            MvPolynomial twoCircles.MarkVar ℚ) ∧
        rename x' ((saddleMatrices 2 (C a)).1 1 0) =
          (-(X (tgt y₂) + X (tgt y₃) + C 2⁻¹ * (X (tgt y₀) + X (tgt y₁)) +
            (X (tgt y₁) - X (tgt y₀)) * C a) :
            MvPolynomial twoCircles.MarkVar ℚ) := by
    intro y₀ y₁ y₂ y₃ e₀ e₁ e₂ e₃
    constructor <;> simp [saddleMatrices, saddlePoly, Finset.sum_range_succ, e₀, e₁, e₂, e₃]
    · linear_combination (X (tgt y₀) + X (tgt y₁)) * hC
    · linear_combination -(X (tgt y₂) + X (tgt y₃)) * hC
  rcases saddle_none_symm h₁' with e | e <;> rcases saddle_none_symm h₂' with e' | e' <;>
    try omega
  · obtain ⟨a₁, a₀⟩ := Prod.mk.inj (g₁.symm.trans (hget j₁' 1 e))
    obtain ⟨a₃, a₂⟩ := Prod.mk.inj (g₂.symm.trans (hget j₂' 3 e'))
    obtain ⟨p, q⟩ := hη 0 1 2 3 a₀ a₁ a₂ a₃
    refine ⟨c, a, hc, ?_⟩
    simp only [p, q] at hv
    rw [hv, tgtUp 2 _ 1 rfl _ j₁' e, tgtUp 2 _ 3 rfl _ j₂' e', hv1, hv3]
    simp [before, paritySign, Finsupp.smul_single, Finsupp.single_neg, sub_eq_add_neg]
  · obtain ⟨a₁, a₀⟩ := Prod.mk.inj (g₁.symm.trans (hget j₁' 3 e))
    obtain ⟨a₃, a₂⟩ := Prod.mk.inj (g₂.symm.trans (hget j₂' 1 e'))
    obtain ⟨p, q⟩ := hη 2 3 0 1 a₀ a₁ a₂ a₃
    refine ⟨-c, a, (hc.symm.imp (fun h => by rw [h, neg_neg]) fun h => by rw [h]), ?_⟩
    simp only [p, q] at hv
    rw [hv, tgtUp 2 _ 3 rfl _ j₁' e, tgtUp 2 _ 1 rfl _ j₂' e', hv1, hv3]
    simp [before, paritySign, Finsupp.smul_single, Finsupp.single_neg, sub_eq_add_neg]
    abel

/-- Value. On a circle with four marks only the chains with `1` on the three arcs that do not
close it survive the erasing, and every mark becomes `X`. -/
theorem forget_fourMarks (e : Fin 4 → Fin 2) (i : Fin 4) (a : ℕ) (k : Fin n) :
    fourMarks.forget n (Finsupp.single (srcGen n e) (X (src i) ^ a)) (circleGen n k) =
      if e = ![0, 0, 0, 1] ∧ a = k then 1 else 0 := by
  classical
  have hm : ∀ l, 0 < fourMarks.loopMarks l := fun _ => by norm_num [circleMarking]
  have hclose : ∀ j : Fin 4, fourMarks.IsClosingArc ⟨j, j.isLt.trans_le (by decide +kernel)⟩ ↔
      j = 3 := by
    intro j
    have hget : fourMarks.linkArcs.get ⟨j, j.isLt.trans_le (by decide +kernel)⟩ =
        (src j, src (j + 1)) := by fin_cases j <;> rfl
    constructor
    · rintro ⟨l, fi, la, hfi, hla, h⟩
      rw [hget] at h
      have hl :=
        (Sigma.mk.inj_iff.1 (Sum.inr_injective (Sum.inr_injective (congrArg Prod.fst h)))).2
      have : (la : ℕ) + 1 = 4 := hla
      have hj : j = la := eq_of_heq (hl.trans (by rfl))
      omega
    · rintro rfl
      exact ⟨(0 : Fin 1), (0 : Fin 4), (3 : Fin 4), rfl, rfl, by rw [hget]; rfl⟩
  have hsurv : fourMarks.survivor n hm (circleGen n k) = srcGen n ![0, 0, 0, 1] := by
    funext r
    obtain ⟨j, rfl⟩ := srcPos_surjective r
    show (if fourMarks.IsClosingArc _ then (1 : Fin 2) else 0) = ![0, 0, 0, 1] j
    simp only [hclose]
    fin_cases j <;> rfl
  rw [LinkMarking.forget_apply hm, hsurv]
  by_cases he : e = ![0, 0, 0, 1]
  · subst he
    have hc : fourMarks.collapse (X (src i)) = X (0 : Fin 1) := by
      show MvPolynomial.aeval _ (X (src i)) = _
      rw [MvPolynomial.aeval_X]
      rfl
    have hexp : LinkMarking.loopExponent n (circleGen n k) = Finsupp.single (0 : Fin 1)
      (k : ℕ) := by
      refine Finsupp.ext fun l => ?_
      obtain ⟨q, rfl⟩ := (LinkMarking.get_marklessLoops_bijective (X := circles 1)).2 l
      rw [LinkMarking.loopExponent_get, Subsingleton.elim (α := Fin 1)
        ((minimalMarking (circles 1)).marklessLoops.get q) 0, Finsupp.single_eq_same]
      rfl
    rw [Finsupp.single_eq_same, map_pow, hc, hexp, MvPolynomial.coeff_X_pow]
    simp [(Finsupp.single_injective (0 : Fin 1)).eq_iff]
  · rw [Finsupp.single_eq_of_ne, map_zero, MvPolynomial.coeff_zero, if_neg (fun h => he h.1)]
    exact fun h => he (funext fun j => congrFun h (srcPos j)).symm

/-- Property. Any arc may close a circle: on a cycle of the circle with four marks the erasing reads
the coefficient at the odd generator of any one arc, with the four marks made equal. -/
theorem forget_fourMarks_arc {v : fourMarks.Chain n} (hv : fourMarks.factorDifferential n v = 0)
    (i : Fin 4) (k : Fin n) :
    fourMarks.forget n v (circleGen n k) =
      C (coeff (Finsupp.single 0 (k : ℕ))
        (rename (fun _ => (0 : Fin 1)) (v (srcGen n (Pi.single i 1))))) := by
  classical
  have hm : ∀ l, 0 < fourMarks.loopMarks l := fun _ => by norm_num [circleMarking]
  let a : Fin fourMarks.linkArcs.length := ⟨i, i.isLt.trans_le (by decide +kernel)⟩
  have hidx : fourMarks.onesIndex (n := n) hm (Finset.univ.image fun _ : Fin 1 => a) =
      srcGen n (Pi.single i 1) := by
    funext r
    rcases r with c | b | q
    · exact c.elim0
    · exact (if_congr (by simp [a, Fin.ext_iff]) rfl rfl).trans (Pi.single_apply i 1 _).symm
    · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) q)
  have hexp : LinkMarking.loopExponent n (circleGen n k) = Finsupp.single (0 : Fin 1) (k : ℕ) :=
    KinkMove.loopExponent_circle (circleGen n k)
  rw [LinkMarking.forget_apply_of_arcLoop _ hm hv (c := fun _ => a)
    fun _ => Subsingleton.elim (α := Fin 1) _ _, hexp]
  refine congrArg C (congrArg (coeff _) ?_)
  rw [← hidx, show fourMarks.markLoop = fun _ => (0 : Fin 1) from
    funext fun _ => Subsingleton.elim (α := Fin 1) _ _]

/-- Property. An isomorphism has an inverse that is one. -/
theorem isHomotopyEquivalence_symm {X Y : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X}
    {m' : LinkMarking Y} {p : ZMod 2} {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    (h : m.IsHomotopyEquivalence n m' p f) : ∃ g, m'.IsHomotopyEquivalence n m p g := by
  obtain ⟨hf, g, hg, h₁, h₂⟩ := h
  exact ⟨g, hg, f, hf, h₂, h₁⟩

/-- Non-example. An inverse on one side is not enough: `1 ↦ X` for `n = 3` has a left inverse
that is a morphism, and is no isomorphism. -/
theorem not_isHomotopyEquivalence_oneSided :
    ∃ (f : (minimalMarking (circles 0)).Chain 3 →ₗ[ℚ] (minimalMarking (circles 1)).Chain 3)
      (g : (minimalMarking (circles 1)).Chain 3 →ₗ[ℚ] (minimalMarking (circles 0)).Chain 3),
      (minimalMarking (circles 0)).IsChainMap 3 (minimalMarking (circles 1)) 1 0 0 f ∧
        (minimalMarking (circles 1)).IsChainMap 3 (minimalMarking (circles 0)) 1 0 0 g ∧
        g ∘ₗ f = LinearMap.id ∧
        ¬ (minimalMarking (circles 0)).IsHomotopyEquivalence 3 (minimalMarking (circles 1)) 1 f := by
  classical
  let c : (minimalMarking (circles 0)).Chain 3 →ₗ[ℚ] ℚ :=
    MvPolynomial.lcoeff ℚ 0 ∘ₗ (Finsupp.lapply (emptyGen 3))
  let c' : (minimalMarking (circles 1)).Chain 3 →ₗ[ℚ] ℚ :=
    MvPolynomial.lcoeff ℚ 0 ∘ₗ (Finsupp.lapply (circleGen 3 1))
  let f : (minimalMarking (circles 0)).Chain 3 →ₗ[ℚ] (minimalMarking (circles 1)).Chain 3 :=
    c.smulRight (Finsupp.single (circleGen 3 1) 1)
  let g : (minimalMarking (circles 1)).Chain 3 →ₗ[ℚ] (minimalMarking (circles 0)).Chain 3 :=
    c'.smulRight (Finsupp.single (emptyGen 3) 1)
  have hd0 := differentials_minimal 3 (k := 0) zero_le_one
  have hd1 := differentials_minimal 3 (k := 1) le_rfl
  have hgf : g ∘ₗ f = LinearMap.id := LinearMap.ext fun v => by
    show c' (c v • (Finsupp.single (circleGen 3 1) 1 : (minimalMarking (circles 1)).Chain 3)) •
      (Finsupp.single (emptyGen 3) 1 : (minimalMarking (circles 0)).Chain 3) = v
    rw [map_smul]
    conv_rhs => rw [eq_smul_emptyGen 3 v]
    simp [c, c', constantCoeff_eq]
  refine ⟨f, g, (isChainMap_iff_graded 3 hd0 hd1).2 fun ε i j v hv => ?_,
    (isChainMap_iff_graded 3 hd1 hd0).2 fun ε i j v hv => ?_, hgf, fun h => ?_⟩
  · by_cases h : c v = 0
    · rw [show f v = 0 from (congrArg (fun r : ℚ => r • _) h).trans (zero_smul ℚ _)]
      exact fun γ a ha => by simp at ha
    · obtain ⟨rfl, rfl, rfl⟩ := tridegree_empty 3 hv fun e => h (by rw [e, map_zero])
      show (minimalMarking (circles 1)).HasTridegree 3 (0 + 1) 0 0 (c v • _)
      simpa using hasTridegree_rat_smul 3 (hasTridegree_circleGen 3 1) (c v)
  · by_cases h : c' v = 0
    · rw [show g v = 0 from (congrArg (fun r : ℚ => r • _) h).trans (zero_smul ℚ _)]
      exact fun γ a ha => by simp at ha
    · obtain ⟨k, r, rfl, rfl, rfl, rfl⟩ := eq_smul_circleGen 3 hv fun e => h (by rw [e, map_zero])
      obtain rfl : k = 1 := by
        by_contra hk
        have : circleGen 3 k ≠ circleGen 3 1 := fun e =>
          hk (congrFun e (.inr (.inr ⟨0, by decide +kernel⟩)))
        exact h (by simp [c', this])
      show (minimalMarking (circles 0)).HasTridegree 3 (1 + 1) 0 _ (c' _ • _)
      rw [show (1 : ZMod 2) + 1 = 0 from rfl]
      simpa using hasTridegree_rat_smul 3 (hasTridegree_emptyGen 3) (c' _)
  · obtain ⟨-, g', -, -, h⟩ := (isHomotopyEquivalence_iff_graded 3 hd0 hd1).1 h
    have h2 := DFunLike.congr_fun (LinearMap.congr_fun h (Finsupp.single (circleGen 3 0) 1))
      (circleGen 3 0)
    have hne : circleGen 3 1 ≠ circleGen 3 0 := fun e =>
      absurd (congrFun e (.inr (.inr ⟨0, by decide +kernel⟩))) (by decide)
    simp [f, Finsupp.single_eq_of_ne hne.symm] at h2

/-- Property. On the empty diagram an isomorphism is an even nonzero multiple of the identity. -/
theorem isHomotopyEquivalence_empty {p : ZMod 2}
    {g : emptyMarking.Chain n →ₗ[ℚ] emptyMarking.Chain n}
    (h : emptyMarking.IsHomotopyEquivalence n emptyMarking p g) :
    p = 0 ∧ ∃ c : ℚ, c ≠ 0 ∧ g = c • LinearMap.id := by
  obtain ⟨hhom, g', -, hh, -⟩ := (isHomotopyEquivalence_iff_graded n (differentials_empty n)
    (differentials_empty n)).1 h
  have hgg : g' (g (Finsupp.single (noGen n) 1)) = Finsupp.single (noGen n) 1 :=
    LinearMap.congr_fun hh _
  obtain ⟨c, hc⟩ : ∃ c : ℚ, g (Finsupp.single (noGen n) 1) = c • Finsupp.single (noGen n) 1 :=
    ⟨_, chain_empty_eq n _⟩
  have hg : g = c • LinearMap.id := LinearMap.ext fun v => by
    conv_lhs => rw [chain_empty_eq n v, map_smul, hc]
    conv_rhs => rw [chain_empty_eq n v]
    simp [smul_comm c]
  have hc0 : c ≠ 0 := fun h0 => by
    have h2 := (congrArg g' (hc.trans ((congrArg (· • _) h0).trans (zero_smul ℚ _)))).symm.trans hgg
    exact one_ne_zero (Finsupp.single_eq_zero.1 ((map_zero g').symm.trans h2).symm)
  refine ⟨?_, c, hc0, hg⟩
  classical
  have h1 := (hhom 0 0 0 _ (hasTridegree_noGen n)) (noGen n) 0
  have h0 := (hasTridegree_noGen n) (noGen n) 0
  have e : g (Finsupp.single (noGen n) 1) (noGen n) =
      c • (1 : MvPolynomial emptyMarking.MarkVar ℚ) := by rw [hc]; simp
  have hm : (0 : emptyMarking.MarkVar →₀ ℕ) ∈
    (c • (1 : MvPolynomial emptyMarking.MarkVar ℚ)).support := by
    simp [hc0]
  have a := (h1 (e ▸ hm)).1
  have b := (h0 (by simp)).1
  simpa using a.symm.trans b

/-- Example. An isotopy of the empty diagram that changes nothing has the identity as a map. -/
theorem isStepMap_isotopy_empty (s : Knot.MovieStep (circles 0) (circles 0))
    (hs : s.kind = .isotopy) : IsStepMap n s (𝟙 _) := by
  have hid : (identityMatching emptyMarking).Induces n 0 0 0 LinearMap.id
      (LinearMap.id : totalHomology n (circles 0) →ₗ[ℚ] totalHomology n (circles 0)) :=
    DiscMatching.induces_zero_iff.2 ⟨isChainMap_id n emptyMarking,
      fun ε i j v z hv => by rw [add_zero, add_zero]; exact ⟨z, rfl, hv.2.2.2⟩⟩
  have hp : stepParity (circles 0) (circles 0) s.kind = 0 := by rw [hs]; decide
  have hm : (identityMatching emptyMarking).MatchesOutside :=
    ⟨fun l => l.elim0, fun l => l.elim0, fun r => isEmptyElim r, fun x => isEmptyElim x,
      fun x => isEmptyElim x⟩
  refine ⟨isPresented_isotopy_empty hs, identityMatching emptyMarking,
    ⟨fun l => l.elim0, fun l => l.elim0, fun r => isEmptyElim r, fun x => isEmptyElim x,
      fun x => isEmptyElim x, fun x => isEmptyElim x, fun d => d.1.elim0, ?_⟩,
    ⟨LinearMap.id, ⟨LinearMap.id, 0, fun i x => by rw [add_zero]; exact ⟨x, rfl⟩⟩,
      by rw [hs] at hp ⊢; rw [DiscMatching.IsAssignedMap, hp]
         exact ⟨isLocalMorphism_id n (fun _ _ h => Option.some.inj h)
           (fun _ _ h => Option.some.inj h) hm, isHomotopyEquivalence_id n _⟩, rfl, ?_,
      by rw [hp, hs]; simpa [stepEulerCharacteristic] using hid⟩, fun L' _ _ g f hg hi => ?_⟩
  · have : IsEmpty (circles 0).1.Crossing := Fin.isEmpty'
    have : IsEmpty (Fin emptyMarking.linkArcs.length) :=
      ⟨fun a => (IsEmpty.false (α := emptyMarking.Position) (.inr (.inl a))).elim⟩
    rw [hs]
    exact ⟨⟨Nat.card_of_isEmpty, Nat.card_of_isEmpty, Nat.card_of_isEmpty⟩,
      ⟨@Nat.card_of_isEmpty _ ⟨fun x => isEmptyElim (α := (circles 0).1.Crossing) x.1⟩,
        @Nat.card_of_isEmpty _ ⟨fun x => isEmptyElim (α := Fin emptyMarking.linkArcs.length) x.1⟩,
        @Nat.card_of_isEmpty _ ⟨fun x => isEmptyElim (α := emptyMarking.MarkVar) x.1⟩⟩⟩
  · intro i x
    rw [hs, show ((0 : ℤ), (1 - (n : ℤ)) * stepEulerCharacteristic .isotopy) = 0 by
      simp [stepEulerCharacteristic], add_zero]
    exact ⟨x, rfl⟩
  · obtain rfl := eq_identityMatching_empty L'
    rw [hs] at hg hi hp
    rw [DiscMatching.IsAssignedMap, hp] at hg
    simp only [hp, stepEulerCharacteristic, mul_zero] at hi
    obtain ⟨-, c, hc, rfl⟩ := isHomotopyEquivalence_empty n hg.2
    exact (class_smul n ⟨LinearMap.id, 0, fun i x => by rw [add_zero]; exact ⟨x, rfl⟩⟩ f hc
      ((induces_smul_iff n (fun l => l.elim0) hid c f.1).1 hi)).symm

/-- Comparison. Whatever isomorphism is chosen, an isotopy of the empty diagram has only
the identity as a map. -/
theorem isStepMap_isotopy_empty_iff {s : Knot.MovieStep (circles 0) (circles 0)}
    (hs : s.kind = .isotopy) (φ : homologyObject n (circles 0) ⟶ homologyObject n (circles 0)) :
    IsStepMap n s φ ↔ φ = 𝟙 _ := by
  refine ⟨fun h => ?_, fun h => h ▸ isStepMap_isotopy_empty n s hs⟩
  obtain ⟨-, L, -, ⟨g, f, hg, rfl, -, hind⟩, -⟩ := h
  obtain rfl := eq_identityMatching_empty L
  rw [hs] at hg hind
  simp only [DiscMatching.IsAssignedMap] at hg
  simp only [stepEulerCharacteristic, mul_zero] at hind
  obtain ⟨hp, c, hc, rfl⟩ := isHomotopyEquivalence_empty n hg.2
  rw [hp] at hind
  have hid : (identityMatching emptyMarking).Induces n 0 0 0 LinearMap.id
      (LinearMap.id : totalHomology n (circles 0) →ₗ[ℚ] totalHomology n (circles 0)) :=
    DiscMatching.induces_zero_iff.2 ⟨isChainMap_id n emptyMarking,
      fun ε i j v z hv => by rw [add_zero, add_zero]; exact ⟨z, rfl, hv.2.2.2⟩⟩
  exact class_smul n ⟨LinearMap.id, 0, fun i x => by rw [add_zero]; exact ⟨x, rfl⟩⟩ f hc
    ((induces_smul_iff n (fun l => l.elim0) hid c f.1).1 hind)

/-- Non-example. An isotopy that merges and splits circles is no step of a movie, so it has no map,
although a matching with nothing inside would carry the identity. -/
theorem not_isStepMap_mergingIsotopy :
    ∀ φ, ¬ IsStepMap n mergingIsotopy φ := by
  intro φ h
  obtain ⟨F, G, E, hrep⟩ := h.1
  obtain ⟨-, F', G', I, E', I', -, hr, -⟩ := (Knot.Movie.represents_single _ _ _ _ _).1 hrep
  have hr' : Knot.IsIsotopyStep F' G' E' mergingIsotopy := hr
  obtain ⟨Φ, e, -, -, -, hloop, -⟩ := hr'
  have h0 := (hloop 0 0).1 trivial
  have h1 := (hloop 0 1).1 trivial
  exact absurd (G'.loop.injective (Subtype.ext (h0.trans h1.symm))) (by decide)

/-- Example. For every `n` the saddle from one circle to two has a map, of degree `n - 1`, and it
is not zero: the class `1` goes to one with leading coefficient `n + 1`. -/
theorem isStepMap_saddle (hn : 0 < n) :
    ∃ f : GradedMap n (circles 1) (circles 2), f.1 ≠ 0 ∧
      GradedModule.IsHomogeneous f.1 ((0 : ℤ), (n : ℤ) - 1) ∧
      IsStepMap n saddleStep (classOf f) := by
  classical
  have hm' : ∀ l, 0 < saddleMatching.marking'.loopMarks l := fun _ => two_pos
  have hm : ∀ l, 0 < fourMarks.loopMarks l := fun _ => by norm_num [circleMarking]
  have hdeg : ∀ v : (minimalMarking (circles 1)).Chain n,
      (minimalMarking (circles 1)).IsInDegree n 0 v := fun v γ _ => by
    rw [eq_circleGen n γ]
    exact (indexEquiv_circle n _).1
  obtain ⟨φ, hhom, hind⟩ := DiscMatching.exists_induces (L := saddleMatching) hm'
    (isInsideMap_saddleChainMap n (HasDegree.zero _)).isChainMap
      (fun ε i j v hv => lift_fourMarks n hn hv) fun ε i j v hv => by
    obtain ⟨ht, hd, -, hr⟩ := hv
    dsimp only [saddleMatching, DiscMatching.marking] at v ht hd hr
    have h0 : fourMarks.forget n v = 0 := by
      by_cases hi : i = 0
      · subst hi
        exact eq_zero_of_represents_zero n hdeg (fun w => (differentials_minimal n le_rfl w).1) hr
      · refine Finsupp.ext fun γ => MvPolynomial.ext _ _ fun a => ?_
        by_contra ha
        refine hi ?_
        exact ((ht.forget hm) γ a (mem_support_iff.2 ha)).2.1.symm.trans
          (hdeg (fourMarks.forget n v) γ fun e => ha (by simp [e]))
    refine represents_zero_of_linkCoordinates n ?_
    show linkCoordinates n (circles 2) i (twoCircles.forget n (saddleChainMap n 0 v)) = 0
    exact (congrArg (linkCoordinates n (circles 2) i)
      (forget_saddleChainMap_eq_zero n hd h0)).trans (linkCoordinates_zero n _ i)
  refine ⟨⟨φ, _, hhom⟩, fun hzero => ?_, hhom, isPresented_saddle, saddleMatching,
    isMadeBy_saddle, ⟨saddleChainMap n 0, ⟨φ, _, hhom⟩, isMorseMap_saddle n, rfl, ?_, ?_⟩,
    fun L' _ _ g f' hg hi => ?_⟩
  · replace hzero : φ = 0 := hzero
    let u := fourLift n (C (1 : ℚ) * X 0 ^ 0)
    have hu : fourMarks.IsCycle n 1 0 (2 * ((0 : ℕ) : ℤ) + 1 - n) u :=
      ⟨hasTridegree_fourLift n hn 1 0, factorDifferential_fourLift n _,
        by rw [edgeDifferential_fourMarks]; exact zero_mem _⟩
    obtain ⟨z, hz⟩ := exists_represents (hu.forget hm)
    have hval := (DiscMatching.induces_zero_iff.1 hind).2
    dsimp only [saddleMatching, DiscMatching.marking, DiscMatching.IsCycleOver] at hval
    obtain ⟨z', e', r'⟩ := hval 1 0 (2 * ((0 : ℕ) : ℤ) + 1 - n) u z ⟨hu.1, hu.2.1, hu.2.2, hz⟩
    dsimp only [saddleMatching, DiscMatching.marking'] at r'
    rw [hzero, LinearMap.zero_apply] at e'
    replace e' : incl n (circles 2) 0 (2 * ((0 : ℕ) : ℤ) + 1 - n + ((n : ℤ) - 1)) z' = 0 := e'.symm
    obtain rfl : z' = 0 := incl_injective n (circles 2) _ _ (e'.trans (map_zero _).symm)
    have h := eq_zero_of_represents_zero n (minimal_two_trivial n).1 (minimal_two_trivial n).2 r'
    obtain ⟨q, q', hq, hq', he⟩ := pairUp_cycle n hu.2.1
    have hq1 : q = 1 := by
      rw [fourLift_apply] at hq
      refine rename_injective src (fun i j h => Fin.ext (congrArg
        (fun p : Σ _ : Fin 1, Fin 4 => (p.2 : ℕ)) (Sum.inr_injective (Sum.inr_injective h))))
        (hq.symm.trans ?_)
      simp [liftCoeff]
    let μ : (minimalMarking (circles 2)).Index n := fun r => match r with
      | .inl c => c.elim0
      | .inr (.inl a) => Fin.elim0 (α := Fin 2) (Fin.cast (by decide +kernel) a)
      | .inr (.inr t) => if (minimalMarking (circles 2)).marklessLoops.get t = (0 : Fin 2) then
          (⟨n - 1, by omega⟩ : Fin n) else ⟨0, hn⟩
    have hμ : LinkMarking.loopExponent n μ = Finsupp.single (0 : Fin 2) (n - 1) := by
      refine Finsupp.ext fun l => ?_
      obtain ⟨t, rfl⟩ := (LinkMarking.get_marklessLoops_bijective (X := circles 2)).2 l
      rw [LinkMarking.loopExponent_get, Finsupp.single_apply]
      show (((if _ then _ else _) : Fin n) : ℕ) = _
      split_ifs with h1 h2 h3
      exacts [rfl, absurd h1.symm h2, absurd h3.symm h1, rfl]
    have h' := DFunLike.congr_fun h μ
    rw [Finsupp.zero_apply] at h'
    have hw := (forget_twoCircles n _ q' hq' μ).symm.trans h'
    rw [C_eq_zero, he, hq1, map_one, mul_one, hμ, ← map_ofNat C, mul_comm, coeff_C_mul,
      coeff_splitPoly n hn] at hw
    linarith [(by positivity : (0 : ℚ) ≤ (n : ℚ))]
  · have hq : (1 - (n : ℤ)) * stepEulerCharacteristic saddleStep.kind = (n : ℤ) - 1 := by
      show (1 - (n : ℤ)) * (-1) = _
      ring
    rwa [hq]
  · have hq : (1 - (n : ℤ)) * stepEulerCharacteristic saddleStep.kind = (n : ℤ) - 1 := by
      show (1 - (n : ℤ)) * (-1) = _
      ring
    rwa [hq]
  · have hq : (1 - (n : ℤ)) * stepEulerCharacteristic saddleStep.kind = (n : ℤ) - 1 := by
      show (1 - (n : ℤ)) * (-1) = _
      ring
    rw [hq] at hi
    exact DiscMatching.homologyMap_eq_of_split hn rfl rfl (isMorseMap_saddle n) hg rfl hind hi

/-- Example. A morphism with the shift `[1]`: from the kink to the changed kink, of cohomological
degree `1` and internal degree `-2`, it anticommutes with the differentials of the complexes. -/
theorem isChainMap_shiftUp : km.IsChainMap 2 kmc 0 1 (-2) shiftUp := by
  classical
  refine ⟨0, isHomogeneous_of_monomials 2 changeMatching fun γ d ε i j hv => ?_,
    isHomogeneous_zero 2 changeMatching _ _ _, fun v => ?_, fun v => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hv γ d (by simp)
    obtain ⟨g, rfl⟩ := eq_kinkGen γ
    intro γ' a ha
    obtain ⟨k, rfl⟩ := eq_changedGen γ'
    rw [shiftUp_single, Finsupp.smul_apply, smul_eq_mul, shiftImage, sum_changedGen_apply,
      show rename markCopy (monomial d (1 : ℚ)) = (monomial d 1 : MvPolynomial kmc.MarkVar ℚ) from
        rename_id_apply _] at ha
    obtain ⟨u, hu, w, hw, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ ha)
    obtain rfl := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hu)
    have hD := hasDegree_shiftEntry k g (MvPolynomial.mem_support_iff.1 hw)
    rw [Finsupp.weight_apply] at hD
    obtain ⟨p1, p2, p3⟩ := km.degrees_indexEquiv 2 (kinkGen g)
    obtain ⟨q1, q2, q3⟩ := kmc.degrees_indexEquiv 2 (changedGen k)
    have hs : ∀ {M : Type} [AddCommMonoid M] (f : km.Position → M),
        ∑ r, f r = f (.inl c0) := fun f => Finset.sum_eq_single _ (fun r _ hr => absurd (by
          rcases r with c | a | q
          · exact congrArg Sum.inl (Subsingleton.elim (α := Fin 1) _ _)
          · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) a)
          · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) q)) hr)
        fun h => absurd (Finset.mem_univ _) h
    have hs' : ∀ {M : Type} [AddCommMonoid M] (f : kmc.Position → M),
        ∑ r, f r = f (.inl (⟨0, by decide⟩ : Fin 1)) := fun f => Finset.sum_eq_single _
      (fun r _ hr => absurd (kmc_position r) hr) fun h => absurd (Finset.mem_univ _) h
    rw [hs] at p1 p2 p3
    rw [hs'] at q1 q2 q3
    refine ⟨?_, ?_, ?_⟩
    · rw [← h1, add_zero]
      refine q1.trans (Eq.trans ?_ p1.symm)
      obtain ⟨b, x⟩ := g
      obtain ⟨b', y⟩ := k
      rcases x with x | x <;> rcases y with y | y <;> first
        | rfl
        | (exfalso; revert hw; cases b <;> cases b' <;> simp [shiftEntry, chiBlocks])
    · rw [← h2, p2, q2]
      obtain ⟨b, x⟩ := g
      obtain ⟨b', y⟩ := k
      cases b <;> cases b' <;> first | rfl | (exfalso; revert hw; simp [shiftEntry])
    · rw [← h3]
      change pieceDeg _ _ + 2 * ((_ : km.MarkVar →₀ ℕ).degree : ℤ) =
        pieceDeg _ _ + 2 * (u.degree : ℤ) + -2
      rw [p3, q3]
      have hw2 : (w.sum fun _ c => c • (2 : ℤ)) = 2 * (w.degree : ℤ) := by
        simp [Finsupp.sum, Finsupp.degree_apply, Finset.mul_sum, mul_comm]
      rw [hw2] at hD
      change factorGenDeg 2 true k + 2 * (((u + w : kmc.MarkVar →₀ ℕ)).degree : ℤ) =
        factorGenDeg 2 false g + 2 * ((u : kmc.MarkVar →₀ ℕ).degree : ℤ) + -2
      rw [map_add]
      push_cast
      linarith
  · rw [show paritySign 0 = 1 from rfl, one_smul]
    exact (shiftUp_differentials v).1
  · simp [(shiftUp_differentials v).2, sub_neg_eq_add]

/-- Example. Erasing the mark of a circle is an isomorphism that is no isomorphism of chains: the
inverse is one up to a homotopy that is not zero. -/
theorem isHomotopyEquivalence_markErasing :
    oneMark.IsHomotopyEquivalence n (minimalMarking (circles 1)) 0 (oneMark.forget n) ∧
      (minimalMarking (circles 1)).IsHomotopyEquivalence n oneMark 0 (markBack n) := by
  obtain ⟨h₁, h₂⟩ := isChainMap_markErasing n
  have h : (minimalMarking (circles 1)).IsNullHomotopic n
      (oneMark.forget n ∘ₗ markBack n - LinearMap.id) := by
    rw [forget_markBack]
    exact (sub_self (LinearMap.id : _ →ₗ[ℚ] (minimalMarking (circles 1)).Chain n)).symm ▸
      isNullHomotopic_zero n _
  exact ⟨⟨h₁, markBack n, h₂, isNullHomotopic_markBack n, h⟩,
    h₂, oneMark.forget n, h₁, h, isNullHomotopic_markBack n⟩

/-- Only a morphism of complexes induces a map of homology: some map of the complex of the marked
circle keeps every cycle, so that it could induce the identity, but induces nothing. -/
theorem exists_not_induces (n : ℕ) : ∃ g : oneMark.Chain n →ₗ[ℚ] oneMark.Chain n,
    (∀ v, oneMark.factorDifferential n v = 0 → g v = v) ∧
      ∀ φ, ¬ (identityMatching oneMark).Induces n 0 0 0 g φ := by
  refine ⟨LinearMap.id + markHomotopy n ∘ₗ (oneMark.factorDifferential n).restrictScalars ℚ,
    fun v hv => by simp [hv], fun φ h => ?_⟩
  obtain ⟨K, -, -, hd, -⟩ := h.1
  have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  have h0 := factorDifferential_arcGen n 0 0
  rw [if_pos rfl, zero_add] at h0
  have h1 := factorDifferential_arcGen n 1 n
  rw [if_neg (by decide)] at h1
  have h2 := markHomotopy_single n 1 n
  rw [if_pos ⟨rfl, le_rfl⟩, Nat.sub_self] at h2
  have h3 := hd (Finsupp.single (arcGen n 0) (X theMark ^ 0))
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    LinearMap.restrictScalars_apply] at h3
  rw [h0, map_smul (markHomotopy n), h2, LinearMap.map_smul_of_tower, h1] at h3
  rw [smul_smul, mul_neg, mul_inv_cancel₀ hn, neg_one_smul, add_neg_cancel, map_zero, smul_zero,
    map_zero, add_zero, show paritySign (0 : ZMod 2) = 1 from rfl, one_smul] at h3
  have h4 := DFunLike.congr_fun h3 (arcGen n 1)
  rw [Finsupp.smul_apply, Finsupp.single_eq_same] at h4
  exact smul_ne_zero hn (pow_ne_zero n (X_ne_zero theMark)) h4.symm

/-- Property. The choice of `r` in `IsMorseMap` is harmless: at `r = 0` the matrices read there are
those of `saddleMap n 0`, and every other `r` gives a homotopic map. -/
theorem saddle_r_harmless (r : MvPolynomial (Fin 4) ℚ) (hr : HasDegree r (2 * (n : ℤ) - 4)) :
    (saddleMap n 0 (HasDegree.zero _)).1 =
        Matrix.toLin' (Matrix.fromBlocks 0 (saddleMatrices n 0).2 (saddleMatrices n 0).1 0) ∧
      GradedFactorization.Homotopic (saddleMap n r hr) (saddleMap n 0 (HasDegree.zero _)) :=
  ⟨rfl, homotopic_saddleMap n r 0 hr _⟩

section KinkFrames

open Diagram.Witness

/-- Example. The kink step is a step of a movie: it is what the family of knots
`Knot.kinkFamily` does to the round circle. -/
theorem isPresented_kinkStep : IsPresented kinkStep := by
  classical
  have e0 : Knot.kinkFamily 0 = Knot.kinkLink 0 := Knot.kinkFamily_of_le (by norm_num)
  have hp0 : (kinkDiagram false false true true).IsProjectionOf (Knot.kinkFamily 0) := by
    rw [e0]
    exact Knot.isProjectionOf_kinkLink false Knot.kinkMix_zero
  have hp1 : (kinkDiagram true false true true).IsProjectionOf (Knot.kinkFamily 1) := by
    rw [Knot.kinkFamily_of_ge (by norm_num)]
    exact Knot.isProjectionOf_kinkLink true Knot.kinkMix_one
  obtain ⟨comp₀, par₀, hm₀⟩ := Diagram.PD.PresentsSanity.presents_unlink_of_crossings_eq_empty
    (kinkDiagram false false true true) (crossings_kinkDiagram_false_false true true) (circles 1).2
  let F : Knot.Frame (circles 1) :=
    ⟨1, Knot.kinkFamily 0, kinkDiagram false false true true, hp0, comp₀, par₀, hm₀,
      (finCongr hm₀.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  let G : Knot.Frame kink :=
    ⟨1, Knot.kinkFamily 1, kinkDiagram true false true true, hp1, fun _ => 0, kinkDartPar,
      isMarking_kink, (finCongr isMarking_kink.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  have hs : kinkStep.IsRealizedBy F G Knot.kinkTrace := by
    show Knot.IsReidemeisterStep F G Knot.kinkTrace kinkStep
    refine ⟨Knot.kinkFamily, Equiv.refl _, kinkDiagram true false true true, kinkCentre, 197 / 100,
      1 / 2, ⟨Knot.contDiff_kinkFamily, rfl, fun i θ => rfl, fun t _ x => Iff.rfl⟩, hp1,
      by norm_num, by norm_num, fun t _ => Knot.exists_isProjectionOf_kinkFamily_iff t, ?_,
      Or.inl ⟨0, -kinkArc, kinkArc, Real.pi / 6, 5 * Real.pi / 6,
        Or.inl (Diagram.PlaneDiagram.addsKink_kinkDiagram true true)⟩,
      ⟨fun d => d.1.elim0, fun _ j' => j'.elim0,
        fun _ _ => iff_of_true trivial (Subsingleton.elim (α := Fin 1) _ _),
        fun d => d.1.elim0⟩⟩
    intro t ht i θ
    have h := Knot.kinkLink_disc (Knot.smoothStep_nonneg (1 / 3) (2 / 3) t)
      (Knot.smoothStep_le_one (1 / 3) (2 / 3) t) i θ
    show (Knot.kinkFamily 0 i θ ∉ Knot.vertCylinder _ →
        Knot.kinkFamily t i θ = Knot.kinkFamily 0 i θ) ∧
      (Knot.kinkFamily 0 i θ ∈ Knot.vertCylinder _ →
        Knot.kinkFamily t i θ ∈ Knot.vertCylinder _)
    rw [e0]
    exact h
  exact ⟨F, G, _, Knot.Movie.represents_single_of_isShownBy hs.isShownBy⟩

/-- Non-example. A step that forgets that the circle comes to lie along the loop of the kink is
no step of a movie: no frames of the two diagrams present it. -/
theorem not_isPresented_partialKinkStep : ¬ IsPresented partialKinkStep := by
  rintro ⟨F, G, E, h⟩
  obtain ⟨-, F', G', I, E', I', -, hr, -⟩ := (Knot.Movie.represents_single _ _ _ _ _).1 h
  have hr' : Knot.IsReidemeisterStep F' G' E' partialKinkStep := hr
  obtain ⟨Φ, e, D, c, r, t₀, -, -, -, -, -, -, -, -, -, hdart, -⟩ := hr'
  have hcr : F'.diagram.crossings = ∅ := by
    rw [← F'.isMarking.2.2.2.2.1.image_eq]
    exact Set.image_eq_empty.2 (Set.eq_empty_of_isEmpty (α := Fin 0) _)
  have hn : F'.n = 1 := by
    have h1 := F'.isMarking.2.2.2.2.2.2
    rw [hcr] at h1
    simpa using h1.symm
  have : Subsingleton (Fin G'.n) := by
    have : Subsingleton (Fin F'.n) := by rw [hn]; infer_instance
    exact e.symm.subsingleton
  rcases (hdart (0 : Fin 1) ((⟨0, by decide⟩ : Fin 1), 0)).2 (Subsingleton.elim _ _) with h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)

end KinkFrames

/-- Example. The first Reidemeister move from the circle to the kink has a matching: one strand
inside before, and a face with one corner after. -/
theorem isMadeBy_kinkStep : monogonMatching.IsMadeBy kinkStep :=
  isMadeBy_monogon rfl fun _ _ _ => trivial

/-- Non-example. The partial kink step has the matching of the move, with its isomorphism and
induced map, and still no map: only steps of movies have maps. -/
theorem not_isStepMap_partialKinkStep :
    monogonMatching.IsMadeBy partialKinkStep ∧
      ∀ φ, ¬ IsStepMap n partialKinkStep φ :=
  ⟨isMadeBy_monogon rfl fun _ _ h => Or.inr h, fun _ h => not_isPresented_partialKinkStep h.1⟩

/-- Value. With nothing inside the disc the local morphisms are the rational multiples of the
identity, and none but zero has a shift: multiplication by a mark outside is not local. -/
theorem isLocalMorphism_nothingInside_iff {X : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X}
    {p : ZMod 2} {h q : ℤ} {f : m.Chain n →ₗ[ℚ] m.Chain n} :
    (identityMatching m).IsLocalMorphism n p h q f ↔
      ∃ c : ℚ, f = c • LinearMap.id ∧ (f ≠ 0 → p = 0 ∧ h = 0 ∧ q = 0) := by
  classical
  constructor
  · rintro ⟨-, -, -, ⟨hlin, K, -, hdeg, -⟩, hvars⟩
    have zero : f = 0 → ∃ c : ℚ, f = c • LinearMap.id ∧ (f ≠ 0 → p = 0 ∧ h = 0 ∧ q = 0) :=
      fun h0 => ⟨0, by rw [h0, zero_smul], fun h => absurd h0 h⟩
    by_cases hp : p ≠ 0 ∨ h ≠ 0
    · exact zero (eq_zero_of_nothingInside n m hlin hdeg hp)
    obtain ⟨rfl, rfl⟩ := not_or.1 hp |>.imp not_not.1 not_not.1
    by_cases hq : q = 0
    · subst hq
      obtain ⟨c, hc, -⟩ := eq_smul_id_of_nothingInside n m hlin hdeg
      exact ⟨c, hc, fun _ => ⟨rfl, rfl, rfl⟩⟩
    refine zero (Finsupp.lhom_ext fun γ r => ?_)
    rw [single_of_nothingInside n m hlin, LinearMap.zero_apply]
    suffices h0 : f (Finsupp.single γ 1) γ = 0 by rw [h0, Finsupp.single_zero, smul_zero]
    by_contra hne
    obtain ⟨a, ha⟩ := MvPolynomial.support_nonempty.2 hne
    obtain rfl : a = 0 := Finsupp.ext fun x => by_contra fun hx => hvars x x rfl
      (fun _ hr => (nomatch hr)) (fun _ hr => (nomatch hr)) (Finsupp.single γ 1) (fun δ => by
        rw [Finsupp.single_apply]
        split_ifs <;> simp) γ ((MvPolynomial.mem_vars_iff_mem_support x).2 ⟨a, ha, Finsupp.mem_support_iff.2 hx⟩)
    obtain ⟨-, -, e⟩ := hdeg _ _ _ _ (hasTridegree_single_one n m γ) γ 0 ha
    exact hq (by simpa using e)
  · rintro ⟨c, rfl, h0⟩
    have he : ∀ r r', r' ∈ (identityMatching m).positions r → m.kind r = m.kind r' ∧
        List.Forall₂ (fun x x' => x' ∈ (identityMatching m).marks x) (m.ends r) (m.ends r') := by
      rintro r _ ⟨⟩
      exact ⟨rfl, List.forall₂_same.2 fun _ _ => rfl⟩
    refine ⟨he, fun _ _ _ _ hr => (nomatch hr), fun _ _ _ _ hr => (nomatch hr), ?_, ?_⟩
    · by_cases hf : (c • LinearMap.id : m.Chain n →ₗ[ℚ] m.Chain n) = 0
      · rw [hf]
        exact ⟨isOutsideLinear_zero n _ _ _, 0, isOutsideLinear_zero n _ _ _,
          isHomogeneous_zero n _ _ _ _, isHomogeneous_zero n _ _ _ _, fun v => by simp,
          fun v => by simp⟩
      obtain ⟨rfl, rfl, rfl⟩ := h0 hf
      exact DiscMatching.isInsideMap_zero_iff.2 ⟨DiscMatching.isOutsideLinear_smul c
        (isInsideMap_id n (fun _ _ h => Option.some.inj h) fun _ _ h => Option.some.inj h).1,
        fun ε i j v hv => by
          rw [add_zero, add_zero, add_zero]
          exact hasTridegree_rat_smul n hv c,
        fun v => by simp [paritySign, LinearMap.map_smul_of_tower], 0, isOutsideLinear_zero n _ _ _,
        isHomogeneous_zero n _ _ _ _, fun v => by simp [LinearMap.map_smul_of_tower]⟩
    · rintro x _ ⟨⟩ - - v hv γ hx
      rw [LinearMap.smul_apply, LinearMap.id_apply, Finsupp.smul_apply] at hx
      obtain ⟨a, ha, hx⟩ := (MvPolynomial.mem_vars_iff_mem_support x).1 hx
      exact hv γ ((MvPolynomial.mem_vars_iff_mem_support x).2 ⟨a, MvPolynomial.support_smul ha, hx⟩)

/-- Comparison. On the matching of the saddle of a circle every saddle map is plus or
minus `η` for some `r`, whatever labelling is used. -/
theorem isMorseMap_unique_saddle {f : fourMarks.Chain n →ₗ[ℚ] twoCircles.Chain n}
    (hf : saddleMatching.IsMorseMap n .saddle f) :
    ∃ (c : ℚ) (r : MvPolynomial (Fin 4) ℚ), (c = 1 ∨ c = -1) ∧ HasDegree r (2 * (n : ℤ) - 4) ∧
      f = c • saddleChainMap n r := by
  classical
  obtain ⟨c, r, hc, hr, hv⟩ := saddle_values n hf
  obtain ⟨-, -, -, -, -, ⟨hX, hR⟩, -⟩ := hf
  obtain ⟨hX', hR'⟩ := isOutsideLinear_saddleChainMap n (c := r)
  refine ⟨c, r, hc, hr, ?_⟩
  let S : fourMarks.Chain n →ₗ[ℚ] twoCircles.Chain n := c • saddleChainMap n r
  have hmul : ∀ (g : fourMarks.Chain n →ₗ[ℚ] twoCircles.Chain n),
      (∀ (x : fourMarks.MarkVar) (v : fourMarks.Chain n),
        g ((X x : MvPolynomial fourMarks.MarkVar ℚ) • v) =
          (X (saddleMarks x) : MvPolynomial twoCircles.MarkVar ℚ) • g v) →
      ∀ (q : MvPolynomial fourMarks.MarkVar ℚ) v, g (q • v) = rename saddleMarks q • g v := by
    intro g hg q
    induction q using MvPolynomial.induction_on with
    | C r => intro v; rw [rename_C, ← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq,
        algebraMap_smul, algebraMap_smul, map_smul]
    | add q q' hq hq' => intro v; rw [add_smul, map_add, map_add, add_smul, hq, hq']
    | mul_X q x hq => intro v; rw [mul_smul, hq, hg, map_mul, rename_X, mul_smul]
  have hup : ∀ (i : Fin 4), (i = 0 ∨ i = 2) → ∀ v, f v = S v →
      f (fourMarks.replaceGen n (srcPos i) (0 : Fin 2) (1 : Fin 2) v) =
        S (fourMarks.replaceGen n (srcPos i) (0 : Fin 2) (1 : Fin 2) v) := by
    intro i hi v h
    have hp : tgtPos i ∈ saddlePositions (srcPos i) := by
      rw [mem_saddlePositions, if_pos hi]; exact rfl
    have e := hR _ _ hp rfl (0 : Fin 2) (1 : Fin 2) v
    have e' := hR' _ _ hp rfl (0 : Fin 2) (1 : Fin 2) v
    refine e.trans ?_
    show _ = c • saddleChainMap n r _
    rw [e', h, smul_comm c]
    show _ • twoCircles.replaceGen n (tgtPos i) (0 : Fin 2) (1 : Fin 2) (c • saddleChainMap n r v) =
      _
    rw [LinearMap.map_smul_of_tower]
  have base : ∀ e, f (Finsupp.single (srcGen n e) 1) = S (Finsupp.single (srcGen n e) 1) := by
    intro e
    obtain ⟨a, b, a', d, rfl⟩ : ∃ a b a' d, e = ![a, b, a', d] :=
      ⟨e 0, e 1, e 2, e 3, by funext i; fin_cases i <;> rfl⟩
    have h00 : f (Finsupp.single (srcGen n ![0, b, 0, d]) 1) =
        S (Finsupp.single (srcGen n ![0, b, 0, d]) 1) := hv b d
    have step : ∀ (i : Fin 4) (e : Fin 4 → Fin 2), (i = 0 ∨ i = 2) → e i = 0 →
        f (Finsupp.single (srcGen n e) 1) = S (Finsupp.single (srcGen n e) 1) →
        f (Finsupp.single (srcGen n (Function.update e i 1)) 1) =
          S (Finsupp.single (srcGen n (Function.update e i 1)) 1) := by
      intro i e hi he h
      have h' := hup i hi _ h
      rw [replaceGen_srcPos, if_pos he, map_zsmul, map_zsmul] at h'
      exact (show IsUnit (paritySign _ : ℤ) by simp only [paritySign]; split_ifs <;>
        simp).smul_left_cancel.1 h'
    have u0 : Function.update ![0, b, 0, d] 0 (1 : Fin 2) = ![1, b, 0, d] := by
      funext i; fin_cases i <;> rfl
    have u2 : Function.update ![0, b, 0, d] 2 (1 : Fin 2) = ![0, b, 1, d] := by
      funext i; fin_cases i <;> rfl
    have u02 : Function.update ![1, b, 0, d] 2 (1 : Fin 2) = ![1, b, 1, d] := by
      funext i; fin_cases i <;> rfl
    have h10 := u0 ▸ step 0 ![0, b, 0, d] (.inl rfl) rfl h00
    fin_cases a <;> fin_cases a'
    · exact h00
    · exact u2 ▸ step 2 ![0, b, 0, d] (.inr rfl) rfl h00
    · exact h10
    · exact u02 ▸ step 2 ![1, b, 0, d] (.inr rfl) rfl h10
  refine Finsupp.lhom_ext fun γ p => ?_
  rw [eq_srcGen n γ, ← mul_one p, ← smul_eq_mul, ← Finsupp.smul_single]
  rw [hmul f (fun x v => hX x _ rfl v), base, LinearMap.smul_apply, LinearMap.smul_apply,
    saddleChainMap_smul, smul_comm]

/-- Property. So every map that `IsMorseMap` allows at this saddle anticommutes with the
differentials of the factorizations on the chains with `1` on the arcs outside, for every `n`. -/
theorem isMorseMap_saddle_anticommutes {f : fourMarks.Chain n →ₗ[ℚ] twoCircles.Chain n}
    (hf : saddleMatching.IsMorseMap n .saddle f) (b d : Fin 2) :
    twoCircles.factorDifferential n (f (Finsupp.single (srcGen n ![0, b, 0, d]) 1)) =
      -f (fourMarks.factorDifferential n (Finsupp.single (srcGen n ![0, b, 0, d]) 1)) := by
  obtain ⟨c, r, -, -, rfl⟩ := isMorseMap_unique_saddle n hf
  rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.map_smul_of_tower,
    saddleChainMap_anticommutes, smul_neg]

/-- Non-example. An isotopy of the plane has nothing inside its disc: the matching with all of a
circle inside is that of no isotopy. -/
theorem not_isMadeBy_isotopy_inside (s : Knot.MovieStep (circles 1) (circles 1))
    (hs : s.kind = .isotopy) : ¬ circleAllInside.IsMadeBy s := by
  rintro ⟨-, -, -, -, -, -, -, h⟩
  rw [hs] at h
  have h' : Nat.card {x : oneMark.MarkVar // (⊥ : oneMark.MarkVar ≃. oneMark.MarkVar) x = none} =
      0 := h.1.2.2
  have : Unique oneMark.MarkVar := ⟨⟨theMark⟩, mark_eq⟩
  rw [card_none _ rfl, Nat.card_unique] at h'
  exact one_ne_zero h'

/-- Non-example. A mark on the boundary of a disc ends one piece inside: two arcs inside that close
up to a circle through their two marks are those of no saddle. -/
theorem not_isMadeBy_saddle_twoArcs :
    ¬ circleInTwoArcs.IsMadeBy
      (Knot.MoveKind.saddle, fun _ _ => False, fun _ _ => False, fun _ _ => False,
        fun _ _ => False) :=
  fun h => not_hasDistinctBoundary_twoArcs h.2.2.2.1

/-- Example. Across a triangle each side is taken to the outer end of its strand. -/
theorem isMadeBy_triangle : triangleMatching.IsMadeBy acrossStep := by
  have hsymm : triangleMatching.symm = triangleMatching := by
    simp [triangleMatching, DiscMatching.symm]
    rfl
  refine ⟨fun l => l.elim0, fun l => l.elim0, fun r r' h => ?_,
    hasDistinctBoundary_triangleMatching, by rw [hsymm]; exact hasDistinctBoundary_triangleMatching,
    fun x x' _ => ?_, fun d _ hd _ _ a' ha => ?_, ?_⟩
  · obtain ⟨rfl, hr⟩ := PEquiv.ofSet_eq_some_iff.1 h
    rcases r' with c | a
    · exact absurd hr Bool.false_ne_true
    refine ⟨rfl, ?_, fun c c' hc => absurd hc Sum.inr_ne_inl⟩
    refine List.forall₂_same.2 fun x hx => ?_
    have key : ∀ a : triangleMarking.Position, a.isRight = true →
        ∀ x ∈ triangleMarking.ends a, isOuterMark x = true := by decide +kernel
    exact PEquiv.ofSet_eq_some_iff.2 ⟨rfl, key _ hr x hx⟩
  · rcases x with p | e | ⟨l, r⟩
    · exact isEmptyElim p
    · rcases x' with p' | e' | ⟨l', r'⟩
      · exact isEmptyElim p'
      · obtain ⟨⟨d | p, _⟩, _⟩ := e
        · obtain ⟨⟨d' | p', _⟩, _⟩ := e'
          · trivial
          · exact isEmptyElim p'
        · exact isEmptyElim p
      · exact l'.elim0
    · exact l.elim0
  · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hd
    obtain ⟨rfl, hy'⟩ := PEquiv.ofSet_eq_some_iff.1 hy
    have ha' : a' = d := by
      rw [show a' = trefoilTriangle.1.opp (trefoilTriangle.1.edge
        (trefoilTriangle.1.edge (trefoilTriangle.1.opp d))) from ha, Diagram.PD.edge_edge]
      exact (show ∀ e : trefoilTriangle.1.Dart,
        trefoilTriangle.1.opp (trefoilTriangle.1.opp e) = e by decide +kernel) d
    subst ha'
    exact hy
  · refine Or.inl ⟨boundsFace_triangleMatching, ?_⟩
    rw [hsymm]
    exact boundsFace_triangleMatching

/-- Non-example. A step across a triangle that leaves every dart where it is has no such
matching: the outer end of a strand would have to go to a side of the triangle. -/
theorem not_isMadeBy_triangle_keep : ¬ triangleMatching.IsMadeBy keepStep := by
  rintro ⟨-, -, -, -, -, -, h, -⟩
  have hmem := h ((0 : Fin 3), 3) ?_ ?_ ?_ ?_ _ rfl
  · obtain ⟨h1, -⟩ := PEquiv.ofSet_eq_some_iff.1 hmem
    exact absurd (congrArg markCode h1) (by decide +kernel)
  all_goals decide +kernel

/-- The isotopy of the plane that takes each dart of the trefoil to its image under `f`. -/
abbrev planeStep (f : trefoilTriangle.1.Dart → trefoilTriangle.1.Dart) :
    Knot.MovieStep trefoilTriangle trefoilTriangle :=
  (Knot.MoveKind.isotopy, fun a a' => a' = f a, fun _ _ => False, fun _ _ => False,
    fun _ _ => False)

/-- Matched crossings are the same crossing for the step.  The matching that keeps the whole trefoil
is that of the isotopy that leaves every dart where it is, and not that of the one that turns the
trefoil, though this takes the diagram to itself. -/
theorem isMadeBy_planeStep :
    (identityMatching (minimalMarking trefoilTriangle)).IsMadeBy (planeStep id) ∧
      ¬ (identityMatching (minimalMarking trefoilTriangle)).IsMadeBy
        (planeStep fun a => (a.1 + 1, a.2)) := by
  have hin : (identityMatching (minimalMarking trefoilTriangle)).HasInside 0 0 0 :=
    ⟨Nat.card_eq_zero.2 (.inl ⟨fun x => Option.some_ne_none _ x.2⟩),
      Nat.card_eq_zero.2 (.inl ⟨fun x => Option.some_ne_none _ x.2⟩),
      Nat.card_eq_zero.2 (.inl ⟨fun x => Option.some_ne_none _ x.2⟩)⟩
  refine ⟨⟨fun l => l.elim0, fun l => l.elim0, fun r r' h => ?_,
    fun x _ r r' hr => absurd hr (Option.some_ne_none _),
    fun x _ r r' hr => absurd hr (Option.some_ne_none _), fun x x' _ => ?_,
    fun d hd => absurd hd (Option.some_ne_none _), hin, hin⟩, fun h => ?_⟩
  · obtain rfl : r = r' := Option.some.inj h
    refine ⟨rfl, List.forall₂_same.2 fun x _ => rfl, fun c c' hc hc' => ?_⟩
    obtain rfl : c = c' := Sum.inl.inj (hc.symm.trans hc')
    rfl
  · rcases x with p | e | ⟨l, r⟩
    · exact isEmptyElim p
    · rcases x' with p' | e' | ⟨l', r'⟩
      · exact isEmptyElim p'
      · obtain ⟨⟨d | p, _⟩, _⟩ := e
        · obtain ⟨⟨d' | p', _⟩, _⟩ := e'
          · trivial
          · exact isEmptyElim p'
        · exact isEmptyElim p
      · exact l'.elim0
    · exact l.elim0
  · have h' := (h.2.2.1 (.inl (0 : Fin 3)) (.inl (0 : Fin 3)) rfl).2.2 _ _ rfl rfl
    exact absurd (congrArg Prod.fst h') (by decide +kernel)

/-- Non-example. Matched pieces have matched marks at their ends: no step keeps the two arcs of a
circle with two marks and exchanges the marks. -/
theorem not_isMadeBy_marksExchanged (s : Knot.MovieStep (circles 1) (circles 1)) :
    ¬ DiscMatching.IsMadeBy (X := circles 1) (Y := circles 1)
      ⟨circleMarking 1 2, circleMarking 1 2, PEquiv.refl _, Equiv.toPEquiv
        ((Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr
          (Equiv.sigmaCongrRight fun _ => Fin.revPerm)))⟩ s :=
  fun h => not_ends_exchangedMarks ⟨0, by decide +kernel⟩ (h.2.2.1 _ _ rfl).2.1

/-- Non-example. No map is local to a disc outside which the diagrams differ: with the two marks of a
circle exchanged not even zero is. -/
theorem not_isLocalMorphism_marksExchanged :
    ¬ exchangedMarks.IsLocalMorphism n 0 0 0 0 :=
  fun h => not_ends_exchangedMarks ⟨0, by decide +kernel⟩ (h.1 _ _ rfl).2

/-- Non-example. A mark on the boundary of the disc ends one piece inside: with both arcs of a circle
with two marks inside a disc and the marks on its boundary, not even zero is local to it. -/
theorem not_isLocalMorphism_twoArcs : ¬ circleInTwoArcs.IsLocalMorphism n 0 0 0 0 :=
  fun h => not_hasDistinctBoundary_twoArcs h.2.1

/-- Non-example. Matched crossings have the same sign: no step changes the crossing of a kink and
keeps all else. -/
theorem not_isMadeBy_crossingChanged (s : Knot.MovieStep kink kinkChanged) :
    ¬ DiscMatching.IsMadeBy (⟨km, kmc, PEquiv.refl _, PEquiv.refl _⟩ :
      DiscMatching kink kinkChanged) s :=
  fun h => absurd (h.2.2.1 (.inl (0 : Fin 1)) (.inl (0 : Fin 1)) rfl).1 (by decide +kernel)

/-- Non-example. Two crossings and two marks inside bound no bigon when the marks lie on the loop of
a kink and on one of the two segments between the crossings. -/
theorem not_boundsFace_twoKinks :
    twoKinksMatching.HasInside 2 0 2 ∧ ¬ twoKinksMatching.BoundsFace 2 := by
  refine ⟨hasInside_twoKinks, ?_⟩
  rintro ⟨-, d, hd, hi, hinj⟩
  have key : ∀ d : twoKinks.1.Dart, twoKinks.1.rot (twoKinks.1.edge (twoKinks.1.rot
        (twoKinks.1.edge d))) = d →
      startsAtFirst ((minimalMarking twoKinks).markAt d) = true →
      startsAtFirst ((minimalMarking twoKinks).markAt
        (twoKinks.1.rot (twoKinks.1.edge d))) = true →
      d.1 = (twoKinks.1.rot (twoKinks.1.edge d)).1 := by
    decide +kernel
  exact zero_ne_one (hinj (Set.mem_Iio.2 two_pos) (Set.mem_Iio.2 one_lt_two)
    (key d hd ((twoKinks_marks _).1 (hi 0 two_pos).2) ((twoKinks_marks _).1 (hi 1 one_lt_two).2)))

/-- Property. At a saddle too the marks of a circle that the step carries to another stay on it, and
no others come to lie there. -/
theorem loop_of_locationFollows {X Y : Σ P : Diagram.PD, P.Orientation} {s : Knot.MovieStep X Y}
    {j : Fin X.1.loops} {j' : Fin Y.1.loops} (h : (∃ k, s.loop j k) ∨ ∃ k, s.loop k j')
    (hj : DiscMatching.LocationFollows s (.inr j) (.inr j')) : s.loop j j' :=
  hj.resolve_right fun hs => h.elim (fun ⟨k, hk⟩ => hs.2.1 k hk) fun ⟨k, hk⟩ => hs.2.2 k hk

/-- Property. A local morphism is linear over the polynomial ring in matched marks, as over the ring
`R'` of the boundary of a disc: with every mark matched, over the ring in all marks. -/
theorem isLocalMorphism_linear {X Y : Σ P : Diagram.PD, P.Orientation} {L : DiscMatching X Y}
    {κ : Type} (x : κ → L.marking.MarkVar) (x' : κ → L.marking'.MarkVar)
    (hx : ∀ k, x' k ∈ L.marks (x k)) {p : ZMod 2} {h q : ℤ}
    {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} (hf : L.IsLocalMorphism n p h q f)
    (a : MvPolynomial κ ℚ) (v : L.marking.Chain n) :
    f (rename x a • v) = rename x' a • f v := by
  induction a using MvPolynomial.induction_on generalizing v with
  | C r =>
    rw [rename_C, rename_C, ← algebraMap_eq, ← algebraMap_eq, algebraMap_smul, algebraMap_smul,
      map_smul]
  | add a b ha hb => rw [map_add, map_add, add_smul, add_smul, map_add, ha, hb]
  | mul_X a k ha =>
    rw [map_mul, map_mul, mul_smul, mul_smul, rename_X, rename_X, ha,
      hf.2.2.2.1.1.1 _ _ (hx k)]

/-- Property. Exchanging two basis elements of one tensor factor is linear over the others: with the
signs of both gradings it commutes with the exchanges in other factors, and with all marks. -/
theorem isOutsideLinear_replaceGen {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X)
    (r : m.Position) (a b : FactorGen n (m.kind r)) :
    DiscMatching.IsOutsideLinear
      (⟨m, m, PEquiv.ofSet {s | s ≠ r}, PEquiv.refl _⟩ : DiscMatching X X) n
      (LinkMarking.genParity n (m.kind r) a + LinkMarking.genParity n (m.kind r) b)
      (LinkMarking.genHeight n (m.kind r) b - LinkMarking.genHeight n (m.kind r) a)
      ((m.replaceGen n r a b).restrictScalars ℚ) := by
  refine ⟨fun x x' hx v => ?_, fun s s' hs hk c d v => ?_⟩
  · obtain rfl := Option.some.inj hx
    exact (m.replaceGen n r a b).map_smul _ v
  · obtain ⟨rfl, hs'⟩ := PEquiv.ofSet_eq_some_iff.1 hs
    exact m.replaceGen_replaceGen n (Ne.symm hs') a b c d v

/-- Example. On free loops, for every `n`, a saddle has its map: the matching of the saddle from
one circle to two is made by that step, marks both sides, and carries `η`. -/
theorem exists_isMorseMap_freeLoops :
    (circles 1).1.loops = 1 ∧ (circles 2).1.loops = 2 ∧ saddleMatching.IsMadeBy saddleStep ∧
      saddleMatching.IsMorseMap n .saddle (saddleChainMap n 0) :=
  ⟨rfl, rfl, isMadeBy_saddle, isMorseMap_saddle n⟩

/-- Example. For the first Reidemeister move an isomorphism of the complexes of a circle and a circle
with a kink, of odd parity, is local to the disc with a strand and a strand with a kink. -/
theorem exists_kinkIsomorphism : ∃ g, monogonMatching.IsLocalMorphism n 1 0 0 g ∧
    monogonMatching.marking.IsHomotopyEquivalence n monogonMatching.marking' 1 g := by
  have key : ∀ L, L = KinkMove.matching → ∃ g, L.IsLocalMorphism n 1 0 0 g ∧
      L.marking.IsHomotopyEquivalence n L.marking' 1 g := by
    rintro L rfl
    exact ⟨_, isLocalMorphism_kinkMove n (KinkMove.isInsideMap_moveMap n),
      (KinkMove.isLocalEquivalence_moveMap n).isHomotopyEquivalence⟩
  exact key _ kinkMove_matching_eq.symm

/-- Value. The map of a kink has odd parity, like those of the Morse moves. -/
theorem stepParity_values :
    stepParity (circles 1) kink .reidemeister = 1 ∧
      stepParity (circles 1) (circles 1) .isotopy = 0 ∧
      stepParity (circles 0) (circles 1) .birth = 1 ∧
      stepParity (circles 1) (circles 2) .saddle = 1 := by
  decide

/-- Value. The map of a second Reidemeister move has even parity. -/
theorem stepParity_bigon :
    stepParity BigonMove.twoCircles BigonMove.bigon .reidemeister = 0 := by
  decide

/-- Property. An isomorphism of parity `p` and one of parity `p'` back give an injective map of the
homology that changes the parity of classes by `p + p'`. -/
theorem exists_injective_of_isHomotopyEquivalence {X Y : Σ P : Diagram.PD, P.Orientation}
    {L : DiscMatching X Y} (hm : ∀ l, 0 < L.marking.loopMarks l)
    (hm' : ∀ l, 0 < L.marking'.loopMarks l) {p p' : ZMod 2}
    {g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}
    (hg : L.marking.IsHomotopyEquivalence n L.marking' p g)
    {h : L.marking'.Chain n →ₗ[ℚ] L.marking.Chain n}
    (hh : L.marking'.IsHomotopyEquivalence n L.marking p' h) :
    ∃ F : totalHomology n X →ₗ[ℚ] totalHomology n X, Function.Injective F ∧
      ∀ ε i j v z, L.IsCycleOver n ε i j v z →
        ∃ z' w, F (incl n X i j z) = incl n X i j z' ∧ Represents n X (ε + (p + p')) i j w z' := by
  obtain ⟨φ, hφ, -⟩ := DiscMatching.existsUnique_induces hm hm' hg.1
  obtain ⟨ψ, hψ, -⟩ := DiscMatching.existsUnique_induces (L := L.symm) hm' hm hh.1
  refine ⟨ψ ∘ₗ φ, (hh.bijective (L := L.symm) hm' hm hψ).1.comp (hg.bijective hm hm' hφ).1,
    fun ε i j v z hv => ?_⟩
  obtain ⟨z', e, r⟩ := (DiscMatching.induces_zero_iff.1 (Checks.KhovanovRozansky.induces_comp
    (P'' := ⊥) (M'' := ⊥) hφ hψ)).2 ε i j v z ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2⟩
  have key : ∀ j' (_ : j' = j) (z' : homologyAt n X i j') w,
      (ψ ∘ₗ φ) (incl n X i j z) = incl n X i j' z' → Represents n X (ε + (p + p')) i j' w z' →
        ∃ z' w, (ψ ∘ₗ φ) (incl n X i j z) = incl n X i j z' ∧
          Represents n X (ε + (p + p')) i j w z' := by
    rintro _ rfl z' w e r
    exact ⟨z', w, e, r⟩
  exact key _ (by simp) z' _ e r

/-- Example and non-example. On the matching of the kink the inclusion of the arc is assigned to the
move, and no isomorphism of the complexes of the circle and the kink has even parity. -/
theorem isAssignedMap_kink (hn : 0 < n) :
    KinkMove.matching.IsAssignedMap n .reidemeister (KinkMove.moveMap n) ∧
      ∀ g, ¬ KinkMove.matching.marking.IsHomotopyEquivalence n KinkMove.matching.marking' 0 g := by
  have hiso : KinkMove.matching.marking.IsHomotopyEquivalence n KinkMove.matching.marking' 1
      (KinkMove.moveMap n) := (KinkMove.isLocalEquivalence_moveMap n).isHomotopyEquivalence
  refine ⟨?_, fun g hg => ?_⟩
  · rw [DiscMatching.IsAssignedMap,
      show stepParity KinkMove.circle KinkMove.kink .reidemeister = 1 by decide]
    exact ⟨isLocalMorphism_kinkMove n (KinkMove.isInsideMap_moveMap n), hiso⟩
  have hm : ∀ l, 0 < KinkMove.matching.marking.loopMarks l := fun _ => two_pos
  have hm' : ∀ l, 0 < KinkMove.matching.marking'.loopMarks l := fun l => l.elim0
  obtain ⟨h, hh⟩ := isHomotopyEquivalence_symm n hiso
  obtain ⟨F, hF, key⟩ := exists_injective_of_isHomotopyEquivalence n
    (L := allInside KinkMove.matching.marking KinkMove.matching.marking') hm hm' hg hh
  have hz : ∀ i j (z : homologyAt n (circles 1) i j), z = 0 := by
    intro i j z
    induction (DiscMatching.span_isCycleOver_of_marked (L := allInside KinkMove.matching.marking
        KinkMove.matching.marking') hm i j ▸ Submodule.mem_top :
      z ∈ Submodule.span ℚ {z | ∃ ε v, (allInside KinkMove.matching.marking
        KinkMove.matching.marking').IsCycleOver n ε i j v z})
        using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨ε, v, hv⟩ := hz
      rcases represents_circle_cases n hv.2.2.2 with ⟨h0, -⟩ | ⟨k, c, rfl, -⟩
      · exact h0
      obtain ⟨z', w, e, r⟩ := key 1 i j v z hv
      obtain rfl : z' = 0 := by
        rcases represents_circle_cases n r with ⟨h0, -⟩ | ⟨_, _, h0, -⟩
        · exact h0
        · exact absurd h0 (by decide)
      rw [map_zero] at e
      exact incl_injective n _ i j ((hF (e.trans (map_zero _).symm)).trans (map_zero _).symm)
    | zero => rfl
    | add x y _ _ hx hy => rw [hx, hy, add_zero]
    | smul d x _ hx => rw [hx, smul_zero]
  obtain ⟨z, hz', -⟩ := represents_circle n ⟨0, hn⟩
  exact hz' (hz _ _ z)

/-- Example. For every `n ≥ 1` the first Reidemeister move that makes a kink has a map, of degree
zero: it is made by its matching, some map assigned to it there induces a morphism, and on every
matching of the step with that disc, whatever the marks, every assigned map induces that one. -/
theorem exists_isStepMap_kinkStep (hn : 0 < n) :
    ∃ f : GradedMap n (circles 1) kink, GradedModule.IsHomogeneous f.1 ((0 : ℤ), (0 : ℤ)) ∧
      IsStepMap n kinkStep (classOf f) := by
  obtain ⟨f, hh, ⟨g, hg, hi⟩, hu⟩ :=
    KinkMove.exists_induces_assigned_isMadeBy hn (s := kinkStep) rfl
  have hq : (1 - (n : ℤ)) * stepEulerCharacteristic kinkStep.kind = 0 := mul_zero _
  have hp : stepParity (circles 1) kink kinkStep.kind = 1 := by decide
  have hA : KinkMove.matching.IsAssignedMap n .reidemeister g := by
    rw [DiscMatching.IsAssignedMap,
      show stepParity KinkMove.circle KinkMove.kink .reidemeister = 1 by decide]
    exact ⟨isLocalMorphism_kinkMove n hg.1, hg.isHomotopyEquivalence⟩
  exact ⟨f, hh, isPresented_kinkStep, KinkMove.matching, isMadeBy_kinkMove,
    ⟨g, f, hA, rfl, by rwa [hq], by rwa [hq, hp]⟩,
    fun L hL _ g' f' hg' hi' => hu L hL g' f' hg' (by rwa [hq, hp] at hi')⟩

/-- Property. For every `n ≥ 1` the first Reidemeister move that makes the kink has exactly one
map, whichever lobe of the kink is taken for its disc. -/
theorem existsUnique_isStepMap_kinkStep (hn : 0 < n) : ∃! φ, IsStepMap n kinkStep φ := by
  obtain ⟨f, -, h⟩ := exists_isStepMap_kinkStep n hn
  exact ⟨_, h, fun _ h' => KinkMove.eq_of_isStepMap hn rfl h' h⟩

/-- Non-example. Two matchings of the marked kink with itself have different discs if one matches
the crossing and the other does not, or one the marks and the other does not, in either order. -/
theorem not_hasDiscOf_kink :
    ¬ DiscMatching.HasDiscOf (X := kink) (Y := kink)
        ⟨monogonMarking, monogonMarking, PEquiv.refl _, ⊥⟩
        ⟨monogonMarking, monogonMarking, ⊥, ⊥⟩ ∧
      ¬ DiscMatching.HasDiscOf (X := kink) (Y := kink)
          ⟨monogonMarking, monogonMarking, ⊥, ⊥⟩
          ⟨monogonMarking, monogonMarking, ⊥, PEquiv.refl _⟩ ∧
      ¬ DiscMatching.HasDiscOf (X := kink) (Y := kink)
          ⟨monogonMarking, monogonMarking, ⊥, PEquiv.refl _⟩
          ⟨monogonMarking, monogonMarking, ⊥, ⊥⟩ := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact nomatch (h.1 (⟨0, by decide⟩ : Fin 1) (⟨0, by decide⟩ : Fin 1)).1 rfl
  · exact nomatch h.2.1 ((⟨0, by decide⟩ : Fin 1), 0) ((⟨0, by decide⟩ : Fin 1), 0) rfl rfl
  · obtain ⟨y, y', hy, -⟩ := h.2.2 loopOfKink loopOfKink rfl
    exact nomatch hy

/-- Property. The uniform clause covers the marks of the matching itself: every map assigned on a
matching made by the step with the disc of the one that gives the map gives it too. -/
theorem isStepMap_same_disc {X Y : Σ P : Diagram.PD, P.Orientation} {s : Knot.MovieStep X Y}
    {φ : homologyObject n X ⟶ homologyObject n Y} (h : IsStepMap n s φ) :
    ∃ L : DiscMatching X Y, L.IsMadeBy s ∧
      ∀ g f, L.IsAssignedMap n s.kind g →
        L.Induces n (stepParity X Y s.kind) 0 ((1 - (n : ℤ)) * stepEulerCharacteristic s.kind) g
          f.1 → φ = classOf f := by
  obtain ⟨-, L, hL, -, hall⟩ := h
  exact ⟨L, hL, hall L hL fun _ => hasDiscOf_self L⟩

section Choice

open DiscMatching

variable {X Y : Σ P : Diagram.PD, P.Orientation}

/-- Value. With at most two arcs and nothing else inside the disc, the endomorphisms inside it of
degree zero are rational multiples of the identity. -/
theorem exists_eq_smul_of_arcs (hn : 0 < n) {m : LinkMarking X} {m' : LinkMarking Y}
    {P : m.Position ≃. m'.Position} {M : m.MarkVar ≃. m'.MarkVar} (hm : ∀ l, 0 < m.loopMarks l)
    (hd : HasDistinctBoundary (X := X) (Y := Y) ⟨m, m', P, M⟩) {a : ℕ} (ha : a ≤ 2)
    (h : HasInside (X := X) (Y := Y) ⟨m, m', P, M⟩ 0 a 0) {T : m.Chain n →ₗ[ℚ] m.Chain n}
    (hT : IsInsideMap (X := X) (Y := X) ⟨m, m, P.trans P.symm, M.trans M.symm⟩ n 0 0 0 T) :
    ∃ c : ℚ, T = c • LinearMap.id := by
  obtain ⟨h₁, h₂, h₃⟩ := arcs_of_hasInside ha hm h
  have hA := arcsInside_source hm h₂ h₁ hd
  obtain ⟨c, -, hc⟩ := hA.exists_constantCoeff_eq hn hT
  exact ⟨c, hA.eq_smul_id hn (fun r s t hr hs ht => h₃ r s t (trans_symm_eq_none_iff.1 hr)
    (trans_symm_eq_none_iff.1 hs) (trans_symm_eq_none_iff.1 ht)) hT hc⟩

/-- Property. For the first two Reidemeister moves, with at most two arcs inside on one side, the
choice of the isomorphism is harmless: when one local isomorphism `g` has a local inverse `u`, every
other one induces the same morphism, up to a nonzero factor. -/
theorem isStepMap_choice_harmless {L : DiscMatching X Y} {s : Knot.MovieStep X Y} (hn : 0 < n)
    (hL : L.IsMadeBy s) {a : ℕ} (ha : a ≤ 2) (h : L.HasInside 0 a 0 ∨ L.symm.HasInside 0 a 0)
    {p : ZMod 2} {g g' : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}
    {u : L.marking'.Chain n →ₗ[ℚ] L.marking.Chain n} (hg : L.IsLocalMorphism n p 0 0 g)
    (hu : L.symm.IsLocalMorphism n p 0 0 u)
    (h₁ : L.marking.IsNullHomotopic n (u ∘ₗ g - LinearMap.id))
    (h₂ : L.marking'.IsNullHomotopic n (g ∘ₗ u - LinearMap.id))
    (hg' : L.IsLocalMorphism n p 0 0 g') (hi : L.marking.IsHomotopyEquivalence n L.marking' p g')
    {f f' : GradedMap n X Y} (hf : L.Induces n p 0 0 g f.1) (hf' : L.Induces n p 0 0 g' f'.1) :
    classOf f = classOf f' := by
  obtain ⟨m, m', P, M⟩ := L
  obtain ⟨hm, hm', hk, hd, hd', -⟩ := hL
  obtain ⟨ψ, hψ, -⟩ := existsUnique_induces (L := symm (X := X) (Y := Y) ⟨m, m', P, M⟩) hm' hm
    hu.2.2.2.1.isChainMap
  have e₁ := hf.comp_eq_id hm h₁ hψ
  have e₂ := hψ.comp_eq_id (L := symm (X := X) (Y := Y) ⟨m, m', P, M⟩) hm' h₂ hf
  obtain ⟨c, hc⟩ : ∃ c : ℚ, f'.1 = c • f.1 := by
    rcases h with h | h
    · obtain ⟨c, hc⟩ := exists_eq_smul_of_arcs n hn hm hd ha h (T := u ∘ₗ g') (by
        have := DiscMatching.isInsideMap_comp (passesThrough_symm fun r r' h => (hk r r' h).1)
          hg'.2.2.2.1 hu.2.2.2.1
        rwa [CharTwo.add_self_eq_zero] at this)
      have h₃ := Checks.KhovanovRozansky.induces_comp (P'' := PEquiv.refl _) (M'' := PEquiv.refl _)
        hf' hψ
      rw [hc, CharTwo.add_self_eq_zero, add_zero] at h₃
      have e := (induces_smul_iff n (L := identityMatching m) hm
        Checks.KhovanovRozansky.induces_id c _).1 h₃
      exact ⟨c, by rw [← LinearMap.id_comp f'.1, ← e₂, LinearMap.comp_assoc, e, LinearMap.comp_smul,
        LinearMap.comp_id]⟩
    · obtain ⟨c, hc⟩ := exists_eq_smul_of_arcs n (m := m') (P := P.symm) (M := M.symm) hn hm' hd' ha
        h (T := g' ∘ₗ u) (by
          have := DiscMatching.isInsideMap_comp (passesThrough_symm (P := P.symm) (M := M.symm)
            fun r r' h => ((hk r' r (P.mem_iff_mem.1 h)).1).symm) hu.2.2.2.1 hg'.2.2.2.1
          rwa [CharTwo.add_self_eq_zero] at this)
      have h₃ := Checks.KhovanovRozansky.induces_comp (P'' := PEquiv.refl _) (M'' := PEquiv.refl _)
        hψ hf'
      rw [hc, CharTwo.add_self_eq_zero, add_zero] at h₃
      have e := (induces_smul_iff n (L := identityMatching m') hm'
        Checks.KhovanovRozansky.induces_id c _).1 h₃
      exact ⟨c, by rw [← LinearMap.comp_id f'.1, ← e₁, ← LinearMap.comp_assoc, e, LinearMap.smul_comp,
        LinearMap.id_comp]⟩
  by_cases h0 : c = 0
  · rw [h0, zero_smul] at hc
    refine congrArg _ (Subtype.ext (LinearMap.ext fun x => ?_))
    obtain rfl : x = 0 := (hi.bijective (L := ⟨m, m', P, M⟩) hm hm' hf').1 (by rw [hc]; simp)
    rw [map_zero, map_zero]
  · exact (class_smul n f f' h0 hc).symm

end Choice

/-- Example. A second Reidemeister move has a matching: two strands inside before, and a face
with two corners after, two circles that cross twice. -/
theorem isMadeBy_bigonStep : BigonMove.matching.IsMadeBy BigonMove.bigonStep :=
  BigonMove.isMadeBy_bigonStep

/-- Property. Across every step the elements on which `ι`, `ε` and `η` are prescribed are unique,
on both sides and for every `n`. -/
theorem existsUnique_isBase_of_isMadeBy {X Y : Σ P : Diagram.PD, P.Orientation}
    {L : DiscMatching X Y} {s : Knot.MovieStep X Y} (h : L.IsMadeBy s) :
    (∃! γ : L.marking.Index n, L.marking.IsBase n γ) ∧
      ∃! γ' : L.marking'.Index n, L.marking'.IsBase n γ' :=
  h.existsUnique_isBase n

section EdgeHomotopy

variable {n : ℕ}

open KinkMove in
/-- Fails. With the kink inside the disc and an arc outside, keeping the oriented resolution and
dropping the other is linear over the outside, of degree zero and commutes with the
factorizations, but it does not commute with the differential of the complex up to homotopy, so it
is no local morphism. -/
theorem exists_not_isLocalMorphism_edge (hn : 2 ≤ n) :
    ∃ f : kinkMarks.Chain n →ₗ[ℚ] kinkMarks.Chain n,
      matching.symm.source.IsOutsideLinear n 0 0 f ∧
      (∀ ε i j v, kinkMarks.HasTridegree n ε i j v → kinkMarks.HasTridegree n ε i j (f v)) ∧
      (∀ v, kinkMarks.factorDifferential n (f v) = f (kinkMarks.factorDifferential n v)) ∧
      ¬ matching.symm.source.IsLocalMorphism n 0 0 0 f := by
  refine ⟨kinkCutoff n, ?_, fun _ _ _ _ => hasTridegree_kinkCutoff, factorDifferential_kinkCutoff,
    ?_⟩
  · refine isOutsideLinear_source_of n (fun r v => kink_ext n fun c e => ?_)
      (fun a b v => kink_ext n fun c e => funext fun y => ?_)
    · rw [kinkCoord_smul, kinkCoord_kinkCutoff, kinkCoord_kinkCutoff, kinkCoord_smul]
      cases c
      · rfl
      · exact (smul_zero _).symm
    · rw [zero_mul, show paritySign 0 = 1 from rfl, one_smul, kinkCoord_replaceGen,
        kinkCoord_kinkCutoff, kinkCoord_kinkCutoff, kinkCoord_replaceGen]
      cases c <;> simp
  · intro hf
    obtain ⟨K, hK⟩ := exists_homotopy_of_isInsideMap kinkMarks kinkMarks _ _ hf.2.2.2.1
    have hd := hK (wideCycle n)
    rw [edgeDifferential_kinkCutoff, kinkCutoff_edgeDifferential, factorDifferential_wideCycle,
      map_zero, smul_zero, add_zero, zero_sub] at hd
    have hv : wideCycle n =
        kinkMarks.factorDifferential n (moveHomotopy n (K (wideCycle n))) := by
      rw [factorDifferential_moveHomotopy, ← hd, map_neg,
        moveHomotopy_edgeDifferential_wideCycle, neg_neg]
    have h := constantCoeff_boundary hn (moveHomotopy n (K (wideCycle n)))
    rw [← hv] at h
    simp [wideCycle] at h

/-- Property. Morphisms of complexes compose: when factors matched by the first matching have
one kind, the composite is a morphism for the composite outside, parities and degrees adding. -/
theorem isInsideMap_comp {X Y Z : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X}
    {m' : LinkMarking Y} {m'' : LinkMarking Z} {P : m.Position ≃. m'.Position}
    {M : m.MarkVar ≃. m'.MarkVar} {P' : m'.Position ≃. m''.Position}
    {M' : m'.MarkVar ≃. m''.MarkVar} (hk : ∀ r r', r' ∈ P r → m.kind r = m'.kind r')
    {p p' : ZMod 2} {q q' : ℤ} {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    {g : m'.Chain n →ₗ[ℚ] m''.Chain n}
    (hf : DiscMatching.IsInsideMap (X := X) (Y := Y) ⟨m, m', P, M⟩ n p 0 q f)
    (hg : DiscMatching.IsInsideMap (X := Y) (Y := Z) ⟨m', m'', P', M'⟩ n p' 0 q' g) :
    DiscMatching.IsInsideMap (X := X) (Y := Z) ⟨m, m'', P.trans P', M.trans M'⟩ n (p + p') 0
      (q + q') (g ∘ₗ f) := by
  have hT : DiscMatching.PassesThrough P M P' M' (P.trans P') (M.trans M') :=
    ⟨fun x x'' h => (PEquiv.mem_trans _ _ _ _).1 h, fun r r'' h => by
      obtain ⟨r', hr, hr'⟩ := (PEquiv.mem_trans _ _ _ _).1 h
      exact ⟨r', hr, hr', hk r r' hr⟩⟩
  obtain ⟨f₁, f₂, f₃, J, J₁, J₂, J₃⟩ := DiscMatching.isInsideMap_zero_iff.1 hf
  obtain ⟨g₁, g₂, g₃, J', J'₁, J'₂, J'₃⟩ := DiscMatching.isInsideMap_zero_iff.1 hg
  refine DiscMatching.isInsideMap_zero_iff.2 ⟨?_, ?_, fun v => ?_, J' ∘ₗ f + paritySign p' •
    (g ∘ₗ J), ?_, ?_, fun v => ?_⟩
  · simpa only [add_zero] using DiscMatching.isOutsideLinear_comp hT f₁ g₁
  · simpa only [add_zero] using
      DiscMatching.isHomogeneous_comp (P'' := P.trans P') (M'' := M.trans M') f₂ g₂
  · simp only [LinearMap.comp_apply, g₃, f₃, map_zsmul, smul_smul, DiscMatching.paritySign_add]
    rw [mul_comm]
  · refine DiscMatching.isOutsideLinear_add ?_ (DiscMatching.isOutsideLinear_zsmul _ ?_)
    · simpa only [zero_add, add_assoc] using DiscMatching.isOutsideLinear_comp hT f₁ J'₁
    · have := DiscMatching.isOutsideLinear_comp hT J₁ g₁
      rwa [add_zero, add_right_comm] at this
  · refine DiscMatching.isHomogeneous_add ?_ (DiscMatching.isHomogeneous_zsmul _ ?_)
    · simpa only [zero_add, add_assoc, add_sub_assoc] using
        DiscMatching.isHomogeneous_comp (P'' := P.trans P') (M'' := M.trans M') f₂ J'₂
    · have := DiscMatching.isHomogeneous_comp (P'' := P.trans P') (M'' := M.trans M') J₂ g₂
      rwa [add_zero, add_right_comm, sub_add_eq_add_sub] at this
  · have hJ := J₃ v
    have hJ' := J'₃ (f v)
    rw [sub_eq_iff_eq_add] at hJ hJ'
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, hJ', hJ, f₃ v,
      g₃, map_add, map_zsmul, smul_add, smul_smul, DiscMatching.paritySign_add]
    rcases DiscMatching.paritySign_eq_one_or p with hs | hs <;>
      rcases DiscMatching.paritySign_eq_one_or p' with hs' | hs' <;>
      simp only [hs, hs', one_smul, neg_smul, mul_one, mul_neg, neg_neg] <;> abel

end EdgeHomotopy

/-- Value. On a circle without marks the identity induces the identity of homology, every `Xᵏ`
being kept by the erasing of no marks. -/
theorem induces_id_markless_values (k : Fin n) :
    (identityMatching (minimalMarking (circles 1))).Induces n 0 0 0 LinearMap.id LinearMap.id ∧
      (minimalMarking (circles 1)).forget n (Finsupp.single (circleGen n k) 1) =
        Finsupp.single (circleGen n k) 1 :=
  ⟨induces_id_markless n, forget_markless n k⟩

/-- Example. The matching of a circle with a kink is the one of the first Reidemeister move, and
some map is assigned on it. -/
theorem kinkStep_isomorphism :
    monogonMatching.IsMadeBy kinkStep ∧ ∃ g, monogonMatching.IsAssignedMap n .reidemeister g := by
  refine ⟨isMadeBy_kinkStep, (exists_kinkIsomorphism n).imp fun g hg => ?_⟩
  rwa [DiscMatching.IsAssignedMap, show stepParity (circles 1) kink .reidemeister = 1 by decide]

/-- Non-example. A map assigned on some matching is not by itself that of a step: with all of a
circle inside, the identity is assigned to an isotopy, but the matching is that of none. -/
theorem isomorphism_not_of_isotopy (s : Knot.MovieStep (circles 1) (circles 1))
    (hs : s.kind = .isotopy) :
    circleAllInside.IsAssignedMap n .isotopy LinearMap.id ∧ ¬ circleAllInside.IsMadeBy s :=
  ⟨⟨(isLocalMorphism_allInside_iff n).2 (isChainMap_id n _), isHomotopyEquivalence_id n _⟩,
    not_isMadeBy_isotopy_inside s hs⟩

/-- Non-example. The identity is assigned on the matching around a triangle, but is not thereby a
map of the step across it that leaves every dart in place. -/
theorem isomorphism_not_of_triangle_keep :
    triangleMatching.IsAssignedMap n .reidemeister LinearMap.id ∧
      ¬ triangleMatching.IsMadeBy keepStep :=
  have h := isMadeBy_triangle
  ⟨⟨isLocalMorphism_id n (fun _ _ h => (PEquiv.ofSet_eq_some_iff.1 h).1.symm)
    (fun _ _ h => (PEquiv.ofSet_eq_some_iff.1 h).1.symm)
    ⟨h.1, h.2.1, fun r r' hr => ⟨(h.2.2.1 r r' hr).1, (h.2.2.1 r r' hr).2.1⟩, h.2.2.2.1,
      h.2.2.2.2.1⟩, isHomotopyEquivalence_id n _⟩, not_isMadeBy_triangle_keep⟩

section Inverse

open scoped DirectSum

variable (n : ℕ)

/-- Property. An isomorphism in the homotopy category and an inverse of it induce inverse maps of
homology, when every component without crossings is marked. -/
theorem induces_inverse {X Y : Σ P : Diagram.PD, P.Orientation} {L : DiscMatching X Y}
    (hm : ∀ l, 0 < L.marking.loopMarks l) {p : ZMod 2}
    {g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}
    {h : L.marking'.Chain n →ₗ[ℚ] L.marking.Chain n}
    (hinv : L.marking.IsNullHomotopic n (h ∘ₗ g - LinearMap.id))
    {φ : totalHomology n X →ₗ[ℚ] totalHomology n Y} (hφ : L.Induces n p 0 0 g φ)
    {ψ : totalHomology n Y →ₗ[ℚ] totalHomology n X} (hψ : L.symm.Induces n p 0 0 h ψ) :
    ψ ∘ₗ φ = LinearMap.id :=
  hφ.comp_eq_id hm hinv hψ

/-- Property. An isomorphism in `K_w` induces an isomorphism of homology. -/
theorem bijective_of_isHomotopyEquivalence {X Y : Σ P : Diagram.PD, P.Orientation}
    {L : DiscMatching X Y} (hm : ∀ l, 0 < L.marking.loopMarks l)
    (hm' : ∀ l, 0 < L.marking'.loopMarks l) {p : ZMod 2}
    {g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}
    (hg : L.marking.IsHomotopyEquivalence n L.marking' p g)
    {φ : totalHomology n X →ₗ[ℚ] totalHomology n Y} (hφ : L.Induces n p 0 0 g φ) :
    Function.Bijective φ :=
  hg.bijective hm hm' hφ

/-- Property. For `n = 1`, where the homology of every link is a line, neither the matching nor
the isomorphism matters on any diagrams and for any step, a third Reidemeister move included: two
isomorphisms in `K_w` induce one morphism, up to a nonzero factor. -/
theorem isStepMap_choice_harmless_one {X Y : Σ P : Diagram.PD, P.Orientation}
    {s : Knot.MovieStep X Y} {L L' : DiscMatching X Y} (hL : L.IsMadeBy s) (hL' : L'.IsMadeBy s)
    {p p' : ZMod 2} {g : L.marking.Chain 1 →ₗ[ℚ] L.marking'.Chain 1}
    {g' : L'.marking.Chain 1 →ₗ[ℚ] L'.marking'.Chain 1}
    (hg : L.marking.IsHomotopyEquivalence 1 L.marking' p g)
    (hg' : L'.marking.IsHomotopyEquivalence 1 L'.marking' p' g')
    {f f' : GradedMap 1 X Y} (hf : L.Induces 1 p 0 0 g f.1) (hf' : L'.Induces 1 p' 0 0 g' f'.1) :
    classOf f = classOf f' := by
  classical
  have line : ∀ Z : Σ P : Diagram.PD, P.Orientation,
      ∃ e : totalHomology 1 Z, e ≠ 0 ∧ ∀ x, ∃ a : ℚ, x = a • e := by
    intro Z
    have hr := finrank_linkHomology_one Z.1 Z.2
    have hfin := (finite_linkHomology 1 Z.1 Z.2).1 0 0
    obtain ⟨e, he, hall⟩ := finrank_eq_one_iff'.1 ((hr 0 0).trans (if_pos ⟨rfl, rfl⟩))
    refine ⟨incl 1 Z 0 0 e, fun h0 => he (incl_injective 1 Z 0 0 (h0.trans (map_zero _).symm)),
      fun x => ?_⟩
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, (zero_smul ℚ _).symm⟩
    | of a y =>
      obtain ⟨i, j⟩ := a
      by_cases hij : i = 0 ∧ j = 0
      · obtain ⟨rfl, rfl⟩ := hij
        obtain ⟨c, hc⟩ := hall y
        exact ⟨c, by rw [← hc]; exact map_smul (incl 1 Z 0 0) c e⟩
      · have := (finite_linkHomology 1 Z.1 Z.2).1 i j
        have hs : Subsingleton (linkHomology 1 Z.1 Z.2 i j) :=
          Module.finrank_zero_iff.1 ((hr i j).trans (if_neg hij))
        rw [show y = 0 from hs.elim _ _, map_zero]
        exact ⟨0, (zero_smul ℚ _).symm⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, (add_smul a b _).symm⟩
  obtain ⟨e, he, hX⟩ := line X
  obtain ⟨u, -, hY⟩ := line Y
  obtain ⟨a, ha⟩ := hY (f.1 e)
  obtain ⟨b, hb⟩ := hY (f'.1 e)
  have ha0 : a ≠ 0 := fun h0 => he <|
    (bijective_of_isHomotopyEquivalence 1 hL.1 hL.2.1 hg hf).1 <| by
    rw [ha, h0, zero_smul, map_zero]
  have hb0 : b ≠ 0 := fun h0 => he <|
      (bijective_of_isHomotopyEquivalence 1 hL'.1 hL'.2.1 hg' hf').1 <| by
    rw [hb, h0, zero_smul, map_zero]
  refine Quot.sound ⟨Units.mk0 (b / a) (div_ne_zero hb0 ha0), ?_⟩
  show f'.1 = (b / a) • f.1
  refine LinearMap.ext fun x => ?_
  obtain ⟨c, rfl⟩ := hX x
  rw [LinearMap.smul_apply, map_smul, map_smul, ha, hb, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp

end Inverse

section Morphisms

variable {X Y : Σ P : Diagram.PD, P.Orientation} (n : ℕ)

/-- Property. A map that is the identity outside a disc tensored with a map inside is a morphism
of the complexes, with the same shifts. -/
theorem isChainMap_of_isInsideMap {L : DiscMatching X Y} {p : ZMod 2} {h q : ℤ}
    {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} (hf : L.IsInsideMap n p h q f) :
    L.marking.IsChainMap n L.marking' p h q f := by
  exact hf.isChainMap

/-- Example. `ι`, `ε` and `η` are morphisms `C(D) → C(D')⟨1⟩` of internal degree `1 - n`, `1 - n`
and `n - 1`, that is, into the target shifted by `{n - 1}`, `{n - 1}` and `{1 - n}`. -/
theorem isChainMap_morse (hn : 0 < n) :
    emptyMarking.IsChainMap n oneMark 1 0 (1 - n) (unitMap n) ∧
      oneMark.IsChainMap n emptyMarking 1 0 (1 - n) (traceMap n) ∧
        fourMarks.IsChainMap n twoCircles 1 0 ((n : ℤ) - 1) (saddleChainMap n 0) :=
  ⟨isChainMap_of_isInsideMap n (one_smul ℚ (unitMap n) ▸ isInsideMap_unitMap n 1),
    isChainMap_of_isInsideMap n (one_smul ℚ (traceMap n) ▸ isInsideMap_traceMap n hn 1),
    isChainMap_of_isInsideMap n (isInsideMap_saddleChainMap n (HasDegree.zero _))⟩

/-- Non-example. With the two arcs outside the band put inside the disc too, `η` is still a morphism
with the values of `η` on two of the arcs inside; but four arcs inside are no saddle, so it is
no map of one. -/
theorem not_isMorseMap_saddleAllInside :
    fourMarks.IsChainMap n twoCircles 1 0 ((n : ℤ) - 1) (saddleChainMap n 0) ∧
      (∃ r, HasDegree r (2 * (n : ℤ) - 4) ∧ saddleAllInside.IsSaddleMap n r (saddleChainMap n 0)) ∧
        ¬ saddleAllInside.IsMorseMap n .saddle (saddleChainMap n 0) := by
  obtain ⟨-, -, -, r, hr, -, j₁, j₂, j₁', j₂', x, x', c, hc, hj, hj', -, -, -, -, hx, hrest⟩ :=
    isMorseMap_saddle n
  have hlin := isOutsideLinear_saddleChainMap n (c := 0)
  have hl : ∀ {p : ZMod 2} {h : ℤ} {f : fourMarks.Chain n →ₗ[ℚ] twoCircles.Chain n},
      saddleMatching.IsOutsideLinear n p h f → saddleAllInside.IsOutsideLinear n p h f := fun hf =>
    ⟨hf.1, fun r r' hr => by simp at hr⟩
  refine ⟨?_, ⟨r, hr, ?_, j₁, j₂, j₁', j₂', x, x', c, hc, hj, hj', ?_, ?_, ?_, ?_, hx, ?_⟩, ?_⟩
  · exact (isInsideMap_saddleChainMap n (HasDegree.zero _)).isChainMap
  · exact hl hlin
  · rfl
  · rfl
  · rfl
  · rfl
  · exact hrest
  · rintro ⟨-, ⟨⟨-, harcs, -⟩, -⟩, -⟩
    rw [show Nat.card {a // saddleAllInside.positions (.inr (.inl a)) = none} =
        Nat.card (Fin fourMarks.linkArcs.length) from
      Nat.card_congr (Equiv.subtypeUnivEquiv fun a => rfl), Nat.card_fin,
      show fourMarks.linkArcs.length = 4 by decide +kernel] at harcs
    omega

/-- Property. For every `n` and on the matching of any step two maps of its Morse move differ on
cycles by a sign and boundaries, so `ι`, `ε`, `η` inside a disc give one map each up to sign. -/
theorem isMorseMap_unique {L : DiscMatching X Y} {s : Knot.MovieStep X Y} (hL : L.IsMadeBy s)
    {f g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} (hf : L.IsMorseMap n s.kind f)
    (hg : L.IsMorseMap n s.kind g) : ∃ c : ℚ, (c = 1 ∨ c = -1) ∧ ∀ v,
      L.marking.factorDifferential n v = 0 →
        g v - c • f v ∈ LinearMap.range (L.marking'.factorDifferential n) :=
  hg.exists_sub_smul_mem_range hL hf

/-- Property. Morphisms of complexes of cohomological degree zero compose, parities and internal
degrees adding; the homotopies of the two enter with the sign of the parity. -/
theorem isChainMap_comp {Z : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X}
    {m' : LinkMarking Y} {m'' : LinkMarking Z} {p p' : ZMod 2} {q q' : ℤ}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} {g : m'.Chain n →ₗ[ℚ] m''.Chain n}
    (hf : m.IsChainMap n m' p 0 q f) (hg : m'.IsChainMap n m'' p' 0 q' g) :
    m.IsChainMap n m'' (p + p') 0 (q + q') (g ∘ₗ f) := by
  have h := isInsideMap_comp (fun r r' hr => absurd hr (by simp))
    ((isChainMap_iff_allInside n m m').1 hf) ((isChainMap_iff_allInside n m' m'').1 hg)
  rw [PEquiv.bot_trans, PEquiv.bot_trans] at h
  exact (isChainMap_iff_allInside n m m'').2 h

/-- Property. Isomorphisms in `K_w` compose. -/
theorem isHomotopyEquivalence_comp {Z : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X}
    {m' : LinkMarking Y} {m'' : LinkMarking Z} {p p' : ZMod 2} {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    {g : m'.Chain n →ₗ[ℚ] m''.Chain n} (hf : m.IsHomotopyEquivalence n m' p f)
    (hg : m'.IsHomotopyEquivalence n m'' p' g) :
    m.IsHomotopyEquivalence n m'' (p + p') (g ∘ₗ f) := by
  obtain ⟨hf, f', hf', a, b⟩ := hf
  obtain ⟨hg, g', hg', c, d⟩ := hg
  have e₁ : (f' ∘ₗ g') ∘ₗ g ∘ₗ f - LinearMap.id =
      f' ∘ₗ (g' ∘ₗ g - LinearMap.id) ∘ₗ f + (f' ∘ₗ f - LinearMap.id) :=
    LinearMap.ext fun v => by simp
  have e₂ : (g ∘ₗ f) ∘ₗ f' ∘ₗ g' - LinearMap.id =
      g ∘ₗ (f ∘ₗ f' - LinearMap.id) ∘ₗ g' + (g ∘ₗ g' - LinearMap.id) :=
    LinearMap.ext fun v => by simp
  exact ⟨isChainMap_comp n hf hg, f' ∘ₗ g', add_comm p' p ▸ isChainMap_comp n hg' hf',
    e₁ ▸ isNullHomotopic_add n (isNullHomotopic_conj n hf hf' c) a,
    e₂ ▸ isNullHomotopic_add n (isNullHomotopic_conj n hg' hg b) d⟩

/-- Property. Being an isomorphism depends only on the class of a morphism in `K_w`: adding an
endomorphism that is zero up to homotopy changes nothing. -/
theorem isHomotopyEquivalence_add_null {m : LinkMarking X} {f h : m.Chain n →ₗ[ℚ] m.Chain n} (hf : m.IsHomotopyEquivalence n m 0 f)
    (hh : m.IsNullHomotopic n h) (hh' : m.IsChainMap n m 0 0 0 h) :
    m.IsHomotopyEquivalence n m 0 (f + h) := by
  obtain ⟨⟨K, k₁, k₂, k₃, k₄⟩, g, hg, h₁, h₂⟩ := hf
  obtain ⟨J, j₁, j₂, j₃, j₄⟩ := hh'
  refine ⟨⟨K + J, DiscMatching.isHomogeneous_add (P := ⊥) (M := ⊥) k₁ j₁,
    DiscMatching.isHomogeneous_add (P := ⊥) (M := ⊥) k₂ j₂, fun v => ?_, fun v => ?_⟩, g, hg, ?_, ?_⟩
  · simp only [LinearMap.add_apply, map_add, k₃, j₃, smul_add]
  · have := congrArg₂ (· + ·) (k₄ v) (j₄ v)
    simp only [LinearMap.add_apply, map_add, smul_add] at this ⊢
    rw [← sub_eq_zero] at this ⊢
    rw [← this]
    abel
  · have e : g ∘ₗ (f + h) - LinearMap.id = (g ∘ₗ f - LinearMap.id) + g ∘ₗ h ∘ₗ LinearMap.id :=
      LinearMap.ext fun v => by simp; abel
    exact e ▸ isNullHomotopic_add n h₁ (isNullHomotopic_conj n (isChainMap_id n m) hg hh)
  · have e : (f + h) ∘ₗ g - LinearMap.id = (f ∘ₗ g - LinearMap.id) + LinearMap.id ∘ₗ h ∘ₗ g :=
      LinearMap.ext fun v => by simp; abel
    exact e ▸ isNullHomotopic_add n h₂ (isNullHomotopic_conj n hg (isChainMap_id n m) hh)

/-- Non-example. An isomorphism of the whole complexes, even a strict one, need not come from the
parts inside a disc: with nothing inside, the map `1 ↦ 1`, `X ↦ 2 X` of a circle, for `n = 2`,
does not. -/
theorem not_isLocalMorphism_scalePowers :
    ∃ f g : (minimalMarking (circles 1)).Chain 2 →ₗ[ℚ] (minimalMarking (circles 1)).Chain 2,
      (minimalMarking (circles 1)).IsChainMap 2 (minimalMarking (circles 1)) 0 0 0 f ∧
        (minimalMarking (circles 1)).IsChainMap 2 (minimalMarking (circles 1)) 0 0 0 g ∧
          g ∘ₗ f = LinearMap.id ∧ f ∘ₗ g = LinearMap.id ∧
            ¬ (identityMatching (minimalMarking (circles 1))).IsLocalMorphism 2 0 0 0 f := by
  have hd := differentials_minimal 2 (k := 1) le_rfl
  have hc := fun w => (isChainMap_iff_graded 2 hd hd (p := 0) (f := scalePowers 2 w)).2
    fun ε i j v => hasTridegree_scalePowers 2 w
  refine ⟨scalePowers 2 ![1, 2], scalePowers 2 ![1, 2⁻¹], hc _, hc _,
    scalePowers_comp 2 _ _ fun k => by fin_cases k <;> simp,
    scalePowers_comp 2 _ _ fun k => by fin_cases k <;> simp, fun h => ?_⟩
  obtain ⟨r, h, -⟩ := (isLocalMorphism_nothingInside_iff 2).1 h
  have key : ∀ k, ![(1 : ℚ), 2] k = r := fun k => by
    have e := congrArg (fun w : (minimalMarking (circles 1)).Chain 2 =>
      constantCoeff (w (circleGen 2 k))) (LinearMap.congr_fun h (Finsupp.single (circleGen 2 k) 1))
    simpa [scalePowers_apply, circleGen] using e
  simpa using (key 0).trans (key 1).symm

/-- Non-example. To an isotopy that changes nothing this isomorphism of the whole complexes is not
assigned. -/
theorem exists_not_isAssignedMap :
    ∃ f, (minimalMarking (circles 1)).IsHomotopyEquivalence 2 (minimalMarking (circles 1)) 0 f ∧
      ¬ (identityMatching (minimalMarking (circles 1))).IsAssignedMap 2 .isotopy f :=
  have ⟨f, g, hf, hg, e, e', h⟩ := not_isLocalMorphism_scalePowers
  ⟨f, ⟨hf, g, hg, (sub_eq_zero.2 e).symm ▸ isNullHomotopic_zero 2 _,
    (sub_eq_zero.2 e').symm ▸ isNullHomotopic_zero 2 _⟩, fun h' => h h'.1⟩

/-- Non-example. Nor is zero assigned to an isotopy of the empty diagram, though it is local. -/
theorem not_isAssignedMap_zero : ¬ (identityMatching emptyMarking).IsAssignedMap n .isotopy 0 :=
  fun h => not_isHomotopyEquivalence_zero n h.2

/-- Property. The saddle from one circle to two has one map for every `n`: two matchings, whatever
their marks and the arcs chosen on them, give the same morphism up to a nonzero factor. -/
theorem isStepMap_saddle_unique {n : ℕ} (hn : 0 < n)
    {φ ψ : homologyObject n (circles 1) ⟶ homologyObject n (circles 2)}
    (hφ : IsStepMap n saddleStep φ) (hψ : IsStepMap n saddleStep ψ) : φ = ψ := by
  obtain ⟨-, L, -, ⟨g, f, hg, rfl, -, hi⟩, -⟩ := hφ
  obtain ⟨-, L', -, ⟨g', f', hg', rfl, -, hi'⟩, -⟩ := hψ
  refine DiscMatching.homologyMap_eq_of_split hn rfl rfl hg hg' ?_ hi hi'
  show (1 - (n : ℤ)) * (-1) = _
  ring

/-- Property. For every `n` the matching does not matter for the four kinds of steps without a
Reidemeister move: a birth and an isotopy on the empty diagram, the death of a circle and the
saddle that splits one each have exactly one map, computed on whatever matching. -/
theorem isStepMap_matching_harmless {n : ℕ} (hn : 0 < n) :
    (∀ s : Knot.MovieStep (circles 0) (circles 1), s.kind = .birth → ∃! φ, IsStepMap n s φ) ∧
      (∀ s : Knot.MovieStep (circles 1) (circles 0), s.kind = .death → ∃! φ, IsStepMap n s φ) ∧
      (∀ s : Knot.MovieStep (circles 0) (circles 0), s.kind = .isotopy → ∃! φ, IsStepMap n s φ) ∧
      ∃! φ, IsStepMap n saddleStep φ := by
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, ?_⟩
  · obtain ⟨f, -, -, -, -, -, -, h, hu⟩ := isStepMap_birth n hn hs
    exact ⟨_, h, hu⟩
  · obtain ⟨f, -, -, -, -, -, -, h, hu⟩ := isStepMap_death n hn hs
    exact ⟨_, h, hu⟩
  · exact ⟨_, isStepMap_isotopy_empty n s hs, fun φ h => (isStepMap_isotopy_empty_iff n hs φ).1 h⟩
  · obtain ⟨f, -, -, h⟩ := isStepMap_saddle n hn
    exact ⟨_, h, fun φ hφ => isStepMap_saddle_unique hn hφ h⟩

end Morphisms

section Merge

/-- Example. The saddle that splits a circle, seen backwards, presents the one that joins two. -/
theorem isPresented_merge : IsPresented mergeStep := by
  obtain ⟨F, G, E, h⟩ := isPresented_saddle
  exact ⟨G, F, E.reverse, Knot.Movie.represents_single_of_isShownBy
    ((Knot.Movie.represents_single _ F [] G E).1 h).2.reverse⟩

/-- Example. The step that joins two circles has this matching. -/
theorem isMadeBy_merge : mergeMatching.IsMadeBy mergeStep := by
  have hends : ∀ i : Fin 4, fourMarks.ends (srcPos i) = [src i, src (i + 1)] ∧
      twoCircles.ends (tgtPos i) = [tgt i, tgt (![1, 0, 3, 2] i)] := fun i => by
    fin_cases i <;> exact ⟨rfl, rfl⟩
  have hsi : Function.Injective src := fun i j h =>
    Fin.ext (congrArg (fun p : Σ _ : Fin 1, Fin 4 => (p.2 : ℕ))
      (Sum.inr_injective (Sum.inr_injective h)))
  have hinside : ∀ {α : Type} (i : Fin 4) (a : α),
      (if i = 1 ∨ i = 3 then some a else none) = none → i = 0 ∨ i = 2 := fun i a h => by
    fin_cases i <;> simp at h ⊢
  refine ⟨fun _ => Nat.succ_pos _, fun _ => Nat.succ_pos _, fun u u' hu => ?_, ?_, ?_,
    fun x x' hx => ?_, fun d => d.1.elim0, ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := tgtPos_surjective u
    replace hu : mergePositions (tgtPos i) = some u' := hu
    rw [mem_mergePositions] at hu
    split_ifs at hu with hi
    obtain rfl := Option.some.inj hu
    refine ⟨rfl, ?_, fun c => c.elim0⟩
    change List.Forall₂ _ (twoCircles.ends (tgtPos i)) (fourMarks.ends (srcPos i))
    rw [(hends i).1, (hends i).2]
    rcases hi with rfl | rfl <;>
      exact .cons (congrArg some (mergeMarks_tgt _)) (.cons (congrArg some (mergeMarks_tgt _)) .nil)
  · intro x _ u v hu hv a b ha hb
    obtain ⟨i, rfl⟩ := tgtPos_surjective u
    obtain ⟨j, rfl⟩ := tgtPos_surjective v
    replace hu : mergePositions (tgtPos i) = none := hu
    replace hv : mergePositions (tgtPos j) = none := hv
    rw [mem_mergePositions] at hu hv
    change (twoCircles.ends (tgtPos i))[a]? = some x at ha
    change (twoCircles.ends (tgtPos j))[b]? = some x at hb
    rw [(hends _).2] at ha hb
    rcases hinside _ _ hu with rfl | rfl <;> rcases hinside _ _ hv with rfl | rfl <;>
      rcases a with _ | _ | a <;> simp at ha <;> subst ha <;>
      rcases b with _ | _ | b <;> simp [tgt_injective.eq_iff] at hb ⊢
  · intro x _ u v hu hv a b ha hb
    obtain ⟨i, rfl⟩ := srcPos_surjective u
    obtain ⟨j, rfl⟩ := srcPos_surjective v
    replace hu : mergePositions.symm (srcPos i) = none := hu
    replace hv : mergePositions.symm (srcPos j) = none := hv
    rw [mem_mergePositions_symm] at hu hv
    change (fourMarks.ends (srcPos i))[a]? = some x at ha
    change (fourMarks.ends (srcPos j))[b]? = some x at hb
    rw [(hends _).1] at ha hb
    rcases hinside _ _ hu with rfl | rfl <;> rcases hinside _ _ hv with rfl | rfl <;>
      rcases a with _ | _ | a <;> simp at ha <;>
      obtain rfl := Option.some.inj ha <;>
      rcases b with _ | _ | b <;> simp at hb ⊢ <;>
      first | rfl | exact absurd (hsi (Option.some.inj hb)) (by decide)
  · obtain rfl : mergeMarks x = x' := Option.some.inj hx
    obtain ⟨i, rfl⟩ := tgt_bijective.2 x
    rw [mergeMarks_tgt]
    exact Or.inr ⟨rfl, fun k => id, fun k => id⟩
  · refine ⟨Nat.card_eq_zero.2 (Or.inl ⟨fun x => x.1.elim0⟩), ?_,
      Nat.card_eq_zero.2 (Or.inl ⟨fun x => Option.some_ne_none _ x.2⟩)⟩
    refine (Nat.card_congr (Equiv.subtypeEquiv (p := fun i : Fin 4 => i ≠ 1 ∧ i ≠ 3)
      (finCongr (show 4 = twoCircles.linkArcs.length by decide +kernel)) fun i => ?_)).symm.trans ?_
    · exact (show _ ↔ _ from by simp).trans
        (iff_of_eq (congrArg (· = none) (mem_mergePositions i))).symm
    · rw [Nat.card_eq_fintype_card]; decide
  · refine ⟨Nat.card_eq_zero.2 (Or.inl ⟨fun x => x.1.elim0⟩), ?_,
      Nat.card_eq_zero.2 (Or.inl ⟨fun x => Option.some_ne_none _ x.2⟩)⟩
    refine (Nat.card_congr (Equiv.subtypeEquiv (p := fun i : Fin 4 => i ≠ 1 ∧ i ≠ 3)
      (finCongr (show 4 = fourMarks.linkArcs.length by decide +kernel)) fun i => ?_)).symm.trans ?_
    · exact (show _ ↔ _ from by simp).trans
        (iff_of_eq (congrArg (· = none) (mem_mergePositions_symm i))).symm
    · rw [Nat.card_eq_fintype_card]; decide

/-- Example. `η` tensored with the identity of two arcs is a map of the saddle that joins two
circles. -/
theorem isMorseMap_merge : mergeMatching.IsMorseMap n .saddle (mergeChainMap n) := by
  obtain ⟨hout, hshape⟩ := matchesOutside_of_isMadeBy isMadeBy_merge
  have hp : ∀ i : Fin 4, i ≠ 1 → i ≠ 3 → mergePositions (tgtPos i) = none := fun i h1 h3 => by
    rw [mem_mergePositions, if_neg (by tauto)]
  have hq : ∀ i : Fin 4, i ≠ 1 → i ≠ 3 → mergePositions.symm (srcPos i) = none :=
    fun i h1 h3 => by rw [mem_mergePositions_symm, if_neg (by tauto)]
  refine ⟨hout, hshape, ?_, 0, HasDegree.zero _, isOutsideLinear_mergeChainMap n,
    ⟨0, by decide +kernel⟩, ⟨2, by decide +kernel⟩, ⟨0, by decide +kernel⟩,
    ⟨2, by decide +kernel⟩, ![tgt 1, tgt 2, tgt 3, tgt 0], src ∘ ![1, 0, 3, 2], 1, Or.inl rfl,
    by decide, by decide, hp 0 (by decide) (by decide), hp 2 (by decide) (by decide),
    hq 0 (by decide) (by decide), hq 2 (by decide) (by decide),
    fun i => ?_, rfl, rfl, rfl, rfl, fun γ γ' hγ hγ' => ?_⟩
  · simpa [stepEulerCharacteristic] using (isInsideMap_mergeChainMap n).isChainMap
  · fin_cases i <;> exact congrArg some (mergeMarks_tgt _)
  obtain rfl := base_eq_tgtGen n hγ
  obtain rfl := base_eq_srcGen n hγ'
  have v0 : Function.update (fun _ : Fin 4 => (0 : Fin 2)) 0 1 = ![1, 0, 0, 0] := by decide
  have v2 : Function.update (fun _ : Fin 4 => (0 : Fin 2)) 2 1 = ![0, 0, 1, 0] := by decide
  have v02 : Function.update ![1, 0, 0, 0] 2 (1 : Fin 2) = (![1, 0, 1, 0] : Fin 4 → Fin 2) := by
    decide
  have hren : ∀ i j, rename (src ∘ ![1, 0, 3, 2]) ((saddleMatrices n 0).1 i j) =
        rename src ((mergeMatrices n).1 i j) ∧
      rename (src ∘ ![1, 0, 3, 2]) ((saddleMatrices n 0).2 i j) =
        rename src ((mergeMatrices n).2 i j) := fun i j => by
    rw [← (mergeMatrices_eq n i j).1, ← (mergeMatrices_eq n i j).2, rename_rename, rename_rename]
    exact ⟨rfl, rfl⟩
  dsimp only
  simp only [(hren _ _).1, (hren _ _).2]
  rw [tgtUp n _ 0 rfl _ ⟨0, by decide +kernel⟩ rfl, map_zsmul (twoCircles.arcUp n ⟨2, _⟩), v0,
    tgtUp n _ 2 rfl _ ⟨2, by decide +kernel⟩ rfl, tgtUp n _ 2 rfl _ ⟨2, by decide +kernel⟩ rfl, v2,
    v02, srcUp n _ 0 rfl _ ⟨0, by decide +kernel⟩ rfl, srcUp n _ 2 rfl _ ⟨2, by decide +kernel⟩ rfl,
    v0, v2, map_zsmul (fourMarks.arcUp n ⟨2, _⟩), srcUp n _ 2 rfl _ ⟨2, by decide +kernel⟩ rfl, v02]
  simp [before, Fin.sum_univ_four, paritySign, Finsupp.smul_single]
  rw [show (fun _ : Fin 4 => (0 : Fin 2)) = ![0, 0, 0, 0] by decide]
  exact mergeChainMap_inner n

/-- Property. Any two maps of the step that joins two circles are equal. -/
theorem isStepMap_merge_unique (hn : 0 < n)
    {φ ψ : homologyObject n (circles 2) ⟶ homologyObject n (circles 1)}
    (hφ : IsStepMap n mergeStep φ) (hψ : IsStepMap n mergeStep ψ) : φ = ψ := by
  obtain ⟨-, L, -, ⟨g, f, hg, rfl, -, hi⟩, -⟩ := hφ
  obtain ⟨-, L', -, ⟨g', f', hg', rfl, -, hi'⟩, -⟩ := hψ
  refine DiscMatching.homologyMap_eq_of_merge hn rfl rfl hg hg' ?_ hi hi'
  show (1 - (n : ℤ)) * (-1) = _
  ring

/-- Example. For every `n` the saddle from two circles to one has a map, of degree `n - 1`, that
is not zero and is the only one. -/
theorem isStepMap_merge (hn : 0 < n) :
    ∃ f : GradedMap n (circles 2) (circles 1), f.1 ≠ 0 ∧
      GradedModule.IsHomogeneous f.1 ((0 : ℤ), (n : ℤ) - 1) ∧
      IsStepMap n mergeStep (classOf f) ∧
      ∀ ψ, IsStepMap n mergeStep ψ → ψ = classOf f := by
  classical
  have hm' : ∀ l, 0 < mergeMatching.marking'.loopMarks l := fun _ => Nat.succ_pos _
  have hm : ∀ l, 0 < twoCircles.loopMarks l := fun _ => Nat.succ_pos _
  have hdeg : ∀ v : (minimalMarking (circles 1)).Chain n,
      (minimalMarking (circles 1)).IsInDegree n 0 v := fun v γ _ => by
    rw [eq_circleGen n γ]
    exact (indexEquiv_circle n _).1
  have hzero : ∀ ε i j v, mergeMatching.IsCycleOver n ε i j v 0 →
      Represents n (circles 1) (ε + 1) i (j + ((n : ℤ) - 1))
        (fourMarks.forget n (mergeChainMap n v)) 0 := fun ε i j v hv => by
    obtain ⟨ht, hd, -, hr⟩ := hv
    dsimp only [mergeMatching, DiscMatching.marking] at v ht hd hr
    have h0 : twoCircles.forget n v = 0 := by
      by_cases hi : i = 0
      · subst hi
        exact eq_zero_of_represents_zero n (minimal_two_trivial n).1 (minimal_two_trivial n).2 hr
      · refine Finsupp.ext fun γ => MvPolynomial.ext _ _ fun a => ?_
        by_contra ha
        refine hi ?_
        exact ((ht.forget hm) γ a (mem_support_iff.2 ha)).2.1.symm.trans
          ((minimal_two_trivial n).1 (twoCircles.forget n v) γ fun e => ha (by simp [e]))
    refine represents_zero_of_linkCoordinates n ?_
    exact (congrArg (linkCoordinates n (circles 1) i)
      (forget_mergeChainMap_eq_zero n ht hd h0)).trans (linkCoordinates_zero n _ i)
  obtain ⟨φ, hhom, hind⟩ := DiscMatching.exists_induces (L := mergeMatching) hm'
    (isInsideMap_mergeChainMap n).isChainMap (fun ε i j v hv => lift_twoCircles n hv) hzero
  have hq : (1 - (n : ℤ)) * stepEulerCharacteristic mergeStep.kind = (n : ℤ) - 1 := by
    show (1 - (n : ℤ)) * (-1) = _
    ring
  have hstep : IsStepMap n mergeStep (Quot.mk _ ⟨φ, _, hhom⟩) :=
    ⟨isPresented_merge, mergeMatching, isMadeBy_merge,
      ⟨mergeChainMap n, ⟨φ, _, hhom⟩, isMorseMap_merge n, rfl, by rwa [hq], by rwa [hq]⟩,
      fun L' _ _ g f' hg hi => by
        rw [hq] at hi
        exact DiscMatching.homologyMap_eq_of_merge hn rfl rfl (isMorseMap_merge n) hg rfl hind hi⟩
  refine ⟨⟨φ, _, hhom⟩, fun hz => ?_, hhom, hstep,
    fun ψ hψ => isStepMap_merge_unique n hn hψ hstep⟩
  replace hz : φ = 0 := hz
  let u := twoLift n (1 : MvPolynomial (Fin 4) ℚ)
  have hu : twoCircles.IsCycle n 0 0 (2 * (1 - (n : ℤ))) u :=
    ⟨hasTridegree_twoLift n fun d hd => by
      rw [support_one, Finset.mem_singleton] at hd
      simp [hd], factorDifferential_twoLift n _,
      by rw [edgeDifferential_twoCircles]; exact zero_mem _⟩
  obtain ⟨z, hz'⟩ := exists_represents (hu.forget hm)
  have hval := (DiscMatching.induces_zero_iff.1 hind).2
  dsimp only [mergeMatching, DiscMatching.marking, DiscMatching.IsCycleOver] at hval
  obtain ⟨z', e', r'⟩ := hval 0 0 (2 * (1 - (n : ℤ))) u z ⟨hu.1, hu.2.1, hu.2.2, hz'⟩
  dsimp only [mergeMatching, DiscMatching.marking'] at r'
  rw [hz, LinearMap.zero_apply] at e'
  replace e' : incl n (circles 1) 0 (2 * (1 - (n : ℤ)) + ((n : ℤ) - 1)) z' = 0 := e'.symm
  obtain rfl : z' = 0 := incl_injective n (circles 1) _ _ (e'.trans (map_zero _).symm)
  have h := eq_zero_of_represents_zero n hdeg (fun w => (differentials_minimal n le_rfl w).1) r'
  have hs : mergeChainMap n u (srcGen n ![0, 0, 0, 1]) = rename src (-1) := by
    rw [mergeChainMap_survivor, twoLift_apply, twoLift_apply]
    simp [twoCoeff]
  have h' := DFunLike.congr_fun h (circleGen n ⟨0, hn⟩)
  rw [forget_fourMarks_coeff n _ _ hs, Finsupp.zero_apply, C_eq_zero] at h'
  simp at h'

end Merge

section MarkedClasses

open scoped DirectSum

variable (n : ℕ) {X Y : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (ε : ZMod 2) (i j : ℤ)

/-- Property (Proposition 35). When every component is marked, erasing the marks maps
the cycles of the marked diagram onto link homology, in each parity and bidegree, with the sums of
images of the two differentials as kernel: an isomorphism of the marked homology with it. -/
theorem exists_markedClasses_iso (hm : ∀ l, 0 < m.loopMarks l) :
    ∃ F : markedCycles n m ε i j →ₗ[ℚ] (linkComplex n X.1 X.2 ε j).homology i,
      Function.Surjective F ∧ LinearMap.ker F = markedBoundaries n m ε i j ∧
      ∀ v, Represents n X ε i j (m.forget n v.1) (parityInclusion n X i j ε (F v)) := by
  classical
  have hex : ∀ v : markedCycles n m ε i j,
      ∃ y, Represents n X ε i j (m.forget n v.1) (parityInclusion n X i j ε y) := fun v => by
    obtain ⟨z, hz⟩ := exists_represents (v.2.forget hm)
    obtain ⟨y, rfl⟩ := DiscMatching.exists_parityInclusion_eq hz
    exact ⟨y, hz⟩
  choose y hy using hex
  let F : markedCycles n m ε i j →ₗ[ℚ] (linkComplex n X.1 X.2 ε j).homology i :=
    { toFun := y
      map_add' := fun u v => DiscMatching.parityInclusion_injective ε i j ((hy (u + v)).eq
        (by simpa using (hy u).add (hy v)))
      map_smul' := fun c v => DiscMatching.parityInclusion_injective ε i j ((hy (c • v)).eq
        (by simpa using (hy v).smul c)) }
  have hsurj : Function.Surjective F := fun w => by
    obtain ⟨u, hu, hw⟩ := exists_isCycle_represents (n := n) w
    obtain ⟨v, hv, rfl⟩ := LinkMarking.exists_isCycle_forget_eq hm hu
    exact ⟨⟨v, hv⟩, DiscMatching.parityInclusion_injective ε i j ((hy ⟨v, hv⟩).eq hw)⟩
  have hker : LinearMap.ker F = markedBoundaries n m ε i j := by
    ext v
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      have h0 := hy v
      rw [show y v = 0 from h, map_zero] at h0
      exact LinkMarking.exists_eq_of_represents_zero hm v.2 h0
    · rintro ⟨x, z, t, d, e⟩
      refine DiscMatching.parityInclusion_injective ε i j ((hy v).eq ?_)
      rw [map_zero]
      refine represents_zero_of_eq (x := m.forget n x) (z := m.forget n z) (v.2.forget hm).1
        (v.2.forget hm).2.1 (t.forget hm) ?_ ?_
      · rw [← LinkMarking.forget_factorDifferential hm, d, map_zero]
      · rw [← LinkMarking.forget_factorDifferential hm, ← LinkMarking.forget_edgeDifferential hm,
          ← map_add, e]
  exact ⟨F, hsurj, hker, hy⟩

/-- Property. When every component is marked, each morphism of marked complexes, of any shifts,
induces exactly one map of homology. -/
theorem existsUnique_induces_of_marked {L : DiscMatching X Y} {p : ZMod 2} {h q : ℤ}
    {g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} (hm : ∀ l, 0 < L.marking.loopMarks l)
    (hm' : ∀ l, 0 < L.marking'.loopMarks l) (hg : L.marking.IsChainMap n L.marking' p h q g) :
    ∃! φ, L.Induces n p h q g φ :=
  DiscMatching.existsUnique_induces hm hm' hg

end MarkedClasses

section SaddleChoices

variable (n : ℕ) {r : MvPolynomial (Fin 4) ℚ}

/-- Property. Any `r` in `η` gives, on a cycle of the circle with four marks, what `0` gives when
the marks are erased. -/
theorem forget_saddleChainMap_parameter {v : fourMarks.Chain n}
    (hv : fourMarks.factorDifferential n v = 0) :
    twoCircles.forget n (saddleChainMap n r v) = twoCircles.forget n (saddleChainMap n 0 v) := by
  classical
  have hsurj : ∀ e, ∃ q, v (srcGen n e) = rename src q := fun e =>
    (rename_surjective src (fun x => (mark_cases x).imp fun _ h => h.symm) _).imp fun _ h => h.symm
  choose q hq using hsurj
  have hcomp : ∀ p : MvPolynomial (Fin 4) ℚ,
      rename saddleMarks (rename src p) = rename tgt p := fun p => by
    rw [rename_rename]
    exact congrArg (fun f => rename f p) (funext fun _ => rfl)
  have hdiff : saddleChainMap n r v (tgtGen n ![0, 1, 0, 1]) =
      saddleChainMap n 0 v (tgtGen n ![0, 1, 0, 1]) +
        (rename tgt ((X 3 - X 0) * r) * rename saddleMarks (v (srcGen n ![0, 0, 0, 1])) +
          rename tgt ((X 1 - X 2) * r) * rename saddleMarks (v (srcGen n ![0, 1, 0, 0]))) := by
    clear hv hq
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, Finsupp.add_apply, hv, hw, mul_add]; ring
    | single γ p =>
      have hinj : Function.Injective (srcGen n) :=
        fun u v h => funext fun i => congrFun h (srcPos i)
      rw [eq_srcGen n γ, saddleChainMap_single, saddleChainMap_single, Finsupp.smul_apply,
        Finsupp.smul_apply, saddleImage_apply, saddleImage_apply, smul_eq_mul, smul_eq_mul]
      simp only [Finsupp.single_apply, hinj.eq_iff]
      generalize srcVal n γ = e
      obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, e = ![a, b, c, d] :=
        ⟨e 0, e 1, e 2, e 3, by funext i; fin_cases i <;> rfl⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        simp [saddleEntry, innerEntry, outerSign, paritySign, saddleMatrices,
          funext_iff, Fin.forall_fin_succ] <;> ring
  obtain ⟨-, p₀, -, hp₀, -⟩ := pairUp_cycle n hv
  rw [hq, hq, hcomp, hcomp, hp₀, ← map_mul, ← map_mul, ← map_add, ← map_add] at hdiff
  refine Finsupp.ext fun μ => ?_
  rw [forget_twoCircles n _ _ hdiff, forget_twoCircles n _ _ hp₀]
  simp only [map_add, map_mul, pairUp_coefficients_eq n hv (hq _) (hq _)]
  congr 2
  simp [pairUp]
  ring

/-- Property. The choice of `r` is harmless for the map of homology: with any admissible `r` the
four values of `η` in the matrices `saddleMatrices n r` give a morphism of the marked diagrams that
induces the same maps of homology as the one of `r = 0`. -/
theorem induces_saddle_parameter_iff (hr : HasDegree r (2 * (n : ℤ) - 4))
    (φ : totalHomology n (circles 1) →ₗ[ℚ] totalHomology n (circles 2)) :
    saddleMatching.Induces n 1 0 ((n : ℤ) - 1) (saddleChainMap n r) φ ↔
      saddleMatching.Induces n 1 0 ((n : ℤ) - 1) (saddleChainMap n 0) φ := by
  rw [DiscMatching.induces_zero_iff, DiscMatching.induces_zero_iff]
  have heq : ∀ {ε i j z} {v : fourMarks.Chain n}, saddleMatching.IsCycleOver n ε i j v z →
      twoCircles.forget n (saddleChainMap n r v) = twoCircles.forget n (saddleChainMap n 0 v) := by
    intro ε i j z v hv
    obtain ⟨-, hd, -, -⟩ := hv
    dsimp only [saddleMatching, DiscMatching.marking] at hd
    exact forget_saddleChainMap_parameter n (r := r) hd
  constructor
  · rintro ⟨-, h⟩
    refine ⟨(isInsideMap_saddleChainMap n (HasDegree.zero _)).isChainMap, fun ε i j v z hv => ?_⟩
    obtain ⟨z', e, hz⟩ := h ε i j v z hv
    exact ⟨z', e, (heq hv) ▸ hz⟩
  · rintro ⟨-, h⟩
    refine ⟨(isInsideMap_saddleChainMap n hr).isChainMap, fun ε i j v z hv => ?_⟩
    obtain ⟨z', e, hz⟩ := h ε i j v z hv
    exact ⟨z', e, (heq hv).symm ▸ hz⟩

/-- Property. The maps allowed at this saddle are exactly `±η` for the admissible `r`. -/
theorem isMorseMap_saddle_iff (f : fourMarks.Chain n →ₗ[ℚ] twoCircles.Chain n) :
    saddleMatching.IsMorseMap n .saddle f ↔ ∃ (c : ℚ) (r : MvPolynomial (Fin 4) ℚ),
      (c = 1 ∨ c = -1) ∧ HasDegree r (2 * (n : ℤ) - 4) ∧ f = c • saddleChainMap n r := by
  refine ⟨isMorseMap_unique_saddle n, ?_⟩
  rintro ⟨c, r, hc, hr, rfl⟩
  obtain ⟨hout, hshape, hch, q, hq, ⟨hX, hR⟩, j₁, j₂, j₁', j₂', x, x', c₀, hc₀, a₁, a₂, a₃, a₄, a₅,
    a₆, a₇, a₈, a₉, a₁₀, a₁₁, hval⟩ := isMorseMap_saddle_of n hr
  refine ⟨hout, hshape, isChainMap_smul n hch c, q, hq,
    ⟨fun y y' hy v => ?_, fun p p' hp e a b v => ?_⟩,
    j₁, j₂, j₁', j₂', x, x', c * c₀,
    (by rcases hc with rfl | rfl <;> rcases hc₀ with rfl | rfl <;> norm_num), a₁, a₂, a₃, a₄, a₅,
      a₆, a₇, a₈, a₉, a₁₀,
    a₁₁, fun γ γ' hγ hγ' => ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, hX y y' hy v, smul_comm]
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, hR p p' hp e a b v,
      LinearMap.map_smul_of_tower, smul_comm]
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hval γ γ' hγ hγ'
    simp only [LinearMap.smul_apply, mul_smul]
    exact ⟨congrArg (c • ·) h₁, congrArg (c • ·) h₂, congrArg (c • ·) h₃, congrArg (c • ·) h₄⟩

/-- Property. At a saddle twice `η` is no Morse map, so the factor is only a sign. -/
theorem not_isMorseMap_saddle_rescaled :
    ¬ saddleMatching.IsMorseMap 1 .saddle ((2 : ℚ) • saddleChainMap 1 0) := by
  intro h
  obtain ⟨c₀, hc₀, h₀⟩ := saddle_base (isMorseMap_saddle 1)
  obtain ⟨c, hc, hc'⟩ := saddle_base h
  rw [LinearMap.smul_apply, h₀, smul_smul] at hc'
  have hne : tgtGen 1 ![0, 0, 0, 1] ≠ tgtGen 1 ![0, 1, 0, 0] := fun e =>
    absurd (congrFun e (tgtPos 1) : (0 : Fin 2) = 1) (by decide)
  have := congrArg MvPolynomial.constantCoeff (DFunLike.congr_fun hc' (tgtGen 1 ![0, 1, 0, 0]))
  simp [hne, smul_eq_C_mul] at this
  rcases hc with rfl | rfl <;> rcases hc₀ with rfl | rfl <;> norm_num at this

/-- Property. Whatever map the saddle is assigned and whatever `r` is taken in `η`, the two maps of
homology differ by a nonzero factor. -/
theorem isMorseMap_saddle_parameter_harmless (hr : HasDegree r (2 * (n : ℤ) - 4))
    {f : fourMarks.Chain n →ₗ[ℚ] twoCircles.Chain n}
    (hf : saddleMatching.IsMorseMap n .saddle f)
    {φ ψ : totalHomology n (circles 1) →ₗ[ℚ] totalHomology n (circles 2)}
    (hφ : saddleMatching.Induces n 1 0 ((n : ℤ) - 1) f φ)
    (hψ : saddleMatching.Induces n 1 0 ((n : ℤ) - 1) (saddleChainMap n r) ψ) :
    ∃ c : ℚ, c ≠ 0 ∧ φ = c • ψ := by
  obtain ⟨c, r', hc, hr', rfl⟩ := isMorseMap_unique_saddle n hf
  exact ⟨c, ne_zero_of_sign hc, (induces_smul_iff n (fun _ => Nat.succ_pos _)
    ((induces_saddle_parameter_iff n hr' ψ).2 ((induces_saddle_parameter_iff n hr ψ).1 hψ)) c φ).1
      hφ⟩

/-- Value. The trace with `ζ = 1 / (n + 1)` on either circle that the saddle makes undoes it: on
the class of a cycle, `1 / (n + 1)` times the coefficient at the monomials with exponent `n - 1`
there and `k` on the other circle is the coefficient at `Xᵏ` before, so with `ζ = ±1 / (n + 1)`
the composite `εη` is plus or minus the identity, whatever `r`. -/
theorem trace_saddle_eq_self {v : fourMarks.Chain n}
    (hv : fourMarks.factorDifferential n v = 0) (k : Fin n)
    (μ : (minimalMarking (circles 2)).Index n)
    (hμ : LinkMarking.loopExponent n μ (0 : Fin 2) + LinkMarking.loopExponent n μ (1 : Fin 2) =
      n - 1 + k) :
    ((n : ℚ) + 1)⁻¹ * constantCoeff (twoCircles.forget n (saddleChainMap n r v) μ) =
      constantCoeff (fourMarks.forget n v (circleGen n k)) := by
  rw [forget_saddleChainMap_parameter n hv]
  obtain ⟨q, q', hq, hq', he⟩ := pairUp_cycle n hv
  rw [forget_twoCircles n _ q' hq', forget_fourMarks_coeff n v q hq k, constantCoeff_C,
    constantCoeff_C, he, coeff_splitPoly_mul_eq n _ k _ (LinkMarking.loopExponent_lt n μ) hμ,
    inv_mul_cancel_left₀ (by positivity)]

end SaddleChoices

end KhovanovRozansky.Test

end
